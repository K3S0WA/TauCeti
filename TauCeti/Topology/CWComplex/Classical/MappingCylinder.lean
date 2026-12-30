/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.Cylinder
public import TauCeti.Topology.CWComplex.Classical.Pushout
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import TauCeti.Topology.Homotopy.MappingCylinder
import TauCeti.Topology.CWComplex.Classical.Map
import TauCeti.Topology.Category.TopCat.Pushout

/-!
# The CW structure on the mapping cylinder of a cellular map

Let `f : X → Y` be a cellular map of CW complexes. Its mapping cylinder is a CW complex
(`TauCeti.MappingCylinder.cwComplex`) containing `X` and `Y` as subcomplexes. The other cells are
the products of the cells of `X` with the open interval. So every map of CW complexes is, up to
homotopy and a homotopy equivalence of the target, the inclusion of a subcomplex.

The mapping cylinder is the pushout of `Y ← X × {1} → X × I`. The two ends and the interior of the
cylinder make `X × I` a CW complex relative to `X × {1}`, and the attaching maps of its cells
become cellular in `Y`.

## Main definitions and results

* `TauCeti.relCWComplexCylinderOne`: for a relative CW complex `(C, D)`, the cylinder `C × I` as a
  CW complex relative to `C × {1} ∪ D × I`, with cells given by `TauCeti.cellCylinderOneEquiv`.
  This refines `TauCeti.relCWComplexCylinder`, whose base contains both ends.
* `TauCeti.MappingCylinder.cwComplex`: **the mapping cylinder of a cellular map is a CW complex**,
  with cells given by `TauCeti.MappingCylinder.cellEquiv`.
* `TauCeti.MappingCylinder.exists_subcomplex_coe_eq_range_incl` and
  `TauCeti.MappingCylinder.exists_subcomplex_coe_eq_range_mkBase`: the source and the target are
  subcomplexes.
* `TauCeti.MappingCylinder.incl_mem_skeletonLT_iff` and
  `TauCeti.MappingCylinder.mkBase_mem_skeletonLT_iff`: their skeleta are the traces of the skeleta
  of the mapping cylinder.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, the section "Mapping cylinders", and Section 4.1, for the mapping cylinder of a
  cellular map as a CW complex.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits Metric Set Topology Topology.RelCWComplex unitInterval

namespace TauCeti

section Cylinder

variable {X : Type u} [TopologicalSpace X] [T2Space X] (C D : Set X) [RelCWComplex C D]

/-- The two ends of the cylinder on `(C, D)`, relative to the end at `1`: the cells are those of
the end at `0`. -/
@[instance_reducible]
private def relCWComplexCylinderEnds :
    RelCWComplex (C ×ˢ {0, 1} ∪ D ×ˢ univ : Set (X × I)) (C ×ˢ {1} ∪ D ×ˢ univ) :=
  IsEmbedding.relCWComplex (f := fun x : X ↦ (x, (0 : I))) (S := univ) (C := C) (D := D)
    ((isEmbedding_prodMkLeft 0).comp .subtypeVal) isClosed_univ (subset_univ C)
    ((RelCWComplex.isClosed.prod isClosed_singleton).union ((isClosedBase C).prod isClosed_univ))
    (by ext x; simpa using fun h ↦ base_subset_complex h)
    (closure_minimal (image_mono (subset_univ _)) <| by
      convert (isClosed_singleton (x := (0 : I))).preimage (continuous_snd (X := X))
      ext ⟨x, t⟩
      simp [eq_comm])
    (by
      ext ⟨x, t⟩
      simp only [mem_union, mem_prod, mem_image, Prod.mk.injEq, mem_insert_iff,
        mem_singleton_iff, mem_univ, and_true, ← and_assoc, exists_and_right, exists_eq_right,
        eq_comm (a := (0 : I))]
      tauto)

private theorem cellFrontier_inter_ends_subset_skeletonLT (n : ℕ)
    (c : letI := relCWComplexCylinder C D; cell (C ×ˢ (univ : Set I)) n) :
    letI := relCWComplexCylinder C D
    letI := relCWComplexCylinderEnds C D
    cellFrontier n c ∩ (C ×ˢ {0, 1} ∪ D ×ˢ univ) ⊆
      skeletonLT (C ×ˢ {0, 1} ∪ D ×ˢ univ : Set (X × I)) n := by
  let := relCWComplexCylinder C D
  let := relCWComplexCylinderEnds C D
  cases n with
  | zero => exact isEmptyElim c
  | succ n =>
    rw [cellFrontier_relCWComplexCylinder]
    refine .trans ?_ (IsEmbedding.coe_skeletonLT_relCWComplex
      (f := fun x : X ↦ (x, (0 : I))) _ _ _ _ _ _ _ _).superset
    rintro ⟨x, t⟩ ⟨hx, ⟨hxC, rfl | rfl⟩ | hD⟩
    · refine .inr ⟨x, closedCell_subset_skeletonLT n (cellCylinderEquiv n c) ?_, rfl⟩
      exact hx.elim (fun h ↦ cellFrontier_subset_closedCell _ _ h.1) And.left
    · exact .inl (.inl ⟨hxC, rfl⟩)
    · exact .inl (.inr hD)

/-- **The cylinder on a relative CW complex, relative to one end.** For a relative CW complex
`(C, D)`, the cylinder `C × I` is a CW complex relative to `C × {1} ∪ D × I`. -/
@[instance_reducible]
def relCWComplexCylinderOne : RelCWComplex (C ×ˢ (univ : Set I)) (C ×ˢ {1} ∪ D ×ˢ univ) :=
  letI := relCWComplexCylinder C D
  letI := relCWComplexCylinderEnds C D
  relCWComplexTrans _ _ _ (cellFrontier_inter_ends_subset_skeletonLT C D)

/-- The cells of the cylinder on `(C, D)` relative to its end at `1` are the cells of `C`, in the
end at `0`, and the cells of the cylinder relative to both ends. -/
def cellCylinderOneEquiv (n : ℕ) :
    @cell _ _ _ _ (relCWComplexCylinderOne C D) n ≃
      cell C n ⊕ @cell _ _ _ _ (relCWComplexCylinder C D) n :=
  letI := relCWComplexCylinder C D
  letI := relCWComplexCylinderEnds C D
  (relCWComplexTransCellEquiv (cellFrontier_inter_ends_subset_skeletonLT C D) n).trans
    (Equiv.sumCongr (IsEmbedding.relCWComplexCellEquiv _ _ _ _ _ _ _ n) (.refl _))

variable {C D}

/-- The characteristic map of a cell of the end at `0`. -/
@[simp]
theorem map_relCWComplexCylinderOne_inl {n : ℕ} (c : cell C n) (x : Fin n → ℝ) :
    @map _ _ _ _ (relCWComplexCylinderOne C D) n ((cellCylinderOneEquiv C D n).symm (.inl c)) x =
      (map n c x, 0) := by
  let := relCWComplexCylinder C D
  let := relCWComplexCylinderEnds C D
  refine (congrArg (fun e : PartialEquiv _ _ ↦ e x)
    (map_relCWComplexTrans_inl (cellFrontier_inter_ends_subset_skeletonLT C D) n _)).trans
    ((congrFun (IsEmbedding.coe_map_relCWComplex (f := fun x : X ↦ (x, (0 : I)))
      _ _ _ _ _ _ _ n _) x).trans ?_)
  rw [Function.comp_apply, Equiv.apply_symm_apply]

/-- The characteristic map of a cell of the cylinder relative to both ends. -/
@[simp]
theorem map_relCWComplexCylinderOne_inr {n : ℕ} (c : @cell _ _ _ _ (relCWComplexCylinder C D) n) :
    @map _ _ _ _ (relCWComplexCylinderOne C D) n ((cellCylinderOneEquiv C D n).symm (.inr c)) =
      @map _ _ _ _ (relCWComplexCylinder C D) n c :=
  letI := relCWComplexCylinder C D
  letI := relCWComplexCylinderEnds C D
  map_relCWComplexTrans_inr (cellFrontier_inter_ends_subset_skeletonLT C D) n c

end Cylinder

namespace MappingCylinder

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}
  [T2Space X] [CWComplex (univ : Set X)]

attribute [local instance] relCWComplexCylinderOne

variable (f) in
/-- The mapping cylinder is obtained by gluing the cylinder `X × I`, a CW complex relative to its
end `X × {1}`, to `Y` along `f`. -/
private theorem isPushout_relCWBaseInclusion :
    IsPushout (relCWBaseInclusion (univ ×ˢ univ : Set (X × I)))
      (TopCat.ofHom (f.comp ⟨fun p ↦ p.val.1, by fun_prop⟩))
      (TopCat.ofHom ((mkCyl f).comp ⟨fun p ↦ p.val.swap, by fun_prop⟩))
      (TopCat.ofHom (mkBase f)) := by
  refine .of_exists_desc ?_ ?_ fun T a b hab ↦ ?_
  · ext ⟨⟨x, t⟩, ⟨-, ht⟩ | ⟨h, -⟩⟩
    · obtain rfl : t = 1 := ht
      exact mkCyl_one x
    · exact h.elim
  · intro z
    induction z using ind with
    | cyl p => exact .inl ⟨⟨p.swap, ⟨trivial, trivial⟩⟩, rfl⟩
    | base y => exact .inr ⟨y, rfl⟩
  · let a' : C(I × X, T) := a.hom.comp ⟨fun p ↦ ⟨p.swap, ⟨trivial, trivial⟩⟩, by fun_prop⟩
    refine ⟨TopCat.ofHom (lift a' b.hom fun x ↦ ?_), ?_, ?_⟩
    · exact ConcreteCategory.congr_hom hab ⟨(x, 1), .inl ⟨trivial, rfl⟩⟩
    · ext p
      exact lift_mkCyl _ _
    · ext y
      exact lift_mkBase _ _

variable [T2Space Y] [CWComplex (univ : Set Y)]
  (hf : ∀ n : ℕ, MapsTo f (skeletonLT (univ : Set X) n) (skeletonLT (univ : Set Y) n))

include hf

private theorem attachingMap_mem_skeletonLT (n : ℕ) (c : cell (univ ×ˢ univ : Set (X × I)) n)
    (p : ↥(univ ×ˢ {1} ∪ ∅ ×ˢ univ : Set (X × I))) (hp : p.val ∈ cellFrontier n c) :
    f p.val.1 ∈ (skeletonLT (univ : Set Y) n : Set Y) := by
  obtain ⟨c | c, rfl⟩ := (cellCylinderOneEquiv univ ∅ n).symm.surjective c
  · -- The cells of the end `X × {0}` do not meet the end `X × {1}`.
    obtain ⟨y, -, hy⟩ := hp
    rw [map_relCWComplexCylinderOne_inl] at hy
    obtain ⟨-, ht⟩ | ⟨h, -⟩ := p.property
    · exact absurd ((congrArg Prod.snd hy).trans ht) zero_ne_one
    · exact h.elim
  · cases n with
    | zero => exact (isEmpty_cell_relCWComplexCylinder_zero (C := univ) (D := ∅)).elim c
    | succ n =>
      rw [cellFrontier, map_relCWComplexCylinderOne_inr] at hp
      have hp' : p.val ∈ @closedCell _ _ _ _ (relCWComplexCylinder univ ∅) (n + 1) c :=
        image_mono sphere_subset_closedBall hp
      rw [closedCell_relCWComplexCylinder] at hp'
      exact hf (n + 1) (closedCell_subset_skeletonLT n _ hp'.1)

/-- **The mapping cylinder of a cellular map is a CW complex.** It is not an instance, since it
depends on the hypothesis that the map is cellular. -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set (MappingCylinder f)) :=
  (isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLT (attachingMap_mem_skeletonLT hf)

/-- The cells of the mapping cylinder of `f : X → Y` are those of `Y`, those of `X`, and those of
the cylinder on `X` relative to its two ends: the products of the cells of `X` with the open
interval. -/
def cellEquiv (n : ℕ) :
    letI := cwComplex hf
    cell (univ : Set (MappingCylinder f)) n ≃ cell (univ : Set Y) n ⊕
      (cell (univ : Set X) n ⊕ @cell _ _ _ _ (relCWComplexCylinder (univ : Set X) ∅) n) :=
  ((isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLTCellEquiv
    (attachingMap_mem_skeletonLT hf) n).trans
      (Equiv.sumCongr (.refl _) (cellCylinderOneEquiv univ ∅ n))

/-- The characteristic map of a cell of the target. -/
@[simp]
theorem cwComplex_map_cellEquiv_symm_inl {n : ℕ} (c : cell (univ : Set Y) n) (x : Fin n → ℝ) :
    letI := cwComplex hf
    map n ((cellEquiv hf n).symm (.inl c)) x = mkBase f (map n c x) :=
  (isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLT_map_inl
    (attachingMap_mem_skeletonLT hf) n c x

/-- The characteristic map of a cell of the source. -/
@[simp]
theorem cwComplex_map_cellEquiv_symm_inr_inl {n : ℕ} (c : cell (univ : Set X) n)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := cwComplex hf
    map n ((cellEquiv hf n).symm (.inr (.inl c))) x = incl f (map n c x) := by
  let := cwComplex hf
  refine ((isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLT_map_inr
    (attachingMap_mem_skeletonLT hf) n _ x).trans ?_
  exact (congrArg (fun p : X × I ↦ mkCyl f p.swap)
    (map_relCWComplexCylinderOne_inl c x)).trans (incl_apply _).symm

/-- The characteristic map of the product of a cell of the source with the open interval. -/
@[simp]
theorem cwComplex_map_cellEquiv_symm_inr_inr {n : ℕ}
    (c : @cell _ _ _ _ (relCWComplexCylinder (univ : Set X) ∅) n)
    (x : closedBall (0 : Fin n → ℝ) 1) :
    letI := cwComplex hf
    map n ((cellEquiv hf n).symm (.inr (.inr c))) x =
      mkCyl f (@map _ _ _ _ (relCWComplexCylinder (univ : Set X) ∅) n c x).swap := by
  let := cwComplex hf
  refine ((isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLT_map_inr
    (attachingMap_mem_skeletonLT hf) n _ x).trans ?_
  exact congrArg (fun p : X × I ↦ mkCyl f p.swap)
    (congrArg (fun e : PartialEquiv _ _ ↦ e x.val) (map_relCWComplexCylinderOne_inr c))

/-- The open cells of the mapping cylinder coming from the target are the images of its open
cells. -/
@[simp]
theorem cwComplex_openCell_cellEquiv_symm_inl {n : ℕ} (c : cell (univ : Set Y) n) :
    letI := cwComplex hf
    openCell n ((cellEquiv hf n).symm (.inl c)) = mkBase f '' openCell n c := by
  let := cwComplex hf
  rw [openCell, openCell, image_image]
  exact image_congr fun x _ ↦ cwComplex_map_cellEquiv_symm_inl hf c x

/-- The open cells of the mapping cylinder coming from the source are the images of its open
cells. -/
@[simp]
theorem cwComplex_openCell_cellEquiv_symm_inr_inl {n : ℕ} (c : cell (univ : Set X) n) :
    letI := cwComplex hf
    openCell n ((cellEquiv hf n).symm (.inr (.inl c))) = incl f '' openCell n c := by
  let := cwComplex hf
  rw [openCell, openCell, image_image]
  exact image_congr fun x hx ↦
    cwComplex_map_cellEquiv_symm_inr_inl hf c ⟨x, ball_subset_closedBall hx⟩

/-- The other open cells of the mapping cylinder are the images of the open cells of the cylinder
on the source relative to its two ends. -/
@[simp]
theorem cwComplex_openCell_cellEquiv_symm_inr_inr {n : ℕ}
    (c : @cell _ _ _ _ (relCWComplexCylinder (univ : Set X) ∅) n) :
    letI := cwComplex hf
    openCell n ((cellEquiv hf n).symm (.inr (.inr c))) =
      (fun p : X × I ↦ mkCyl f p.swap) ''
        @openCell _ _ _ _ (relCWComplexCylinder (univ : Set X) ∅) n c := by
  let := cwComplex hf
  unfold openCell
  rw [image_image]
  exact image_congr fun x hx ↦
    cwComplex_map_cellEquiv_symm_inr_inr hf c ⟨x, ball_subset_closedBall hx⟩

/-- **The source of a cellular map is a subcomplex of the mapping cylinder.** -/
theorem exists_subcomplex_coe_eq_range_incl :
    letI := cwComplex hf
    ∃ A : CWComplex.Subcomplex (univ : Set (MappingCylinder f)), (A : Set _) = range (incl f) :=
  letI := cwComplex hf
  ⟨rangeSubcomplex (incl f) (fun n c ↦ (cellEquiv hf n).symm (.inr (.inl c)))
    (fun _ c x hx ↦ (cwComplex_map_cellEquiv_symm_inr_inl hf c ⟨x, hx⟩).symm) (image_empty _),
    coe_rangeSubcomplex _ _ _ _⟩

/-- **The target of a cellular map is a subcomplex of the mapping cylinder.** -/
theorem exists_subcomplex_coe_eq_range_mkBase :
    letI := cwComplex hf
    ∃ A : CWComplex.Subcomplex (univ : Set (MappingCylinder f)), (A : Set _) = range (mkBase f) :=
  letI := cwComplex hf
  ⟨rangeSubcomplex (mkBase f) (fun n c ↦ (cellEquiv hf n).symm (.inl c))
    (fun _ c x _ ↦ (cwComplex_map_cellEquiv_symm_inl hf c x).symm) (image_empty _),
    coe_rangeSubcomplex _ _ _ _⟩

/-- The skeleta of the source are the traces on it of the skeleta of the mapping cylinder. -/
theorem incl_mem_skeletonLT_iff {n : ℕ∞} {x : X} :
    letI := cwComplex hf
    incl f x ∈ skeletonLT (univ : Set (MappingCylinder f)) n ↔ x ∈ skeletonLT (univ : Set X) n :=
  letI := cwComplex hf
  mem_skeletonLT_iff_of_map_eq (mapsTo_empty _ _) fun _ c ↦
    ⟨_, fun x hx ↦ (cwComplex_map_cellEquiv_symm_inr_inl hf c ⟨x, hx⟩).symm⟩

/-- The skeleta of the target are the traces on it of the skeleta of the mapping cylinder. -/
theorem mkBase_mem_skeletonLT_iff {n : ℕ∞} {y : Y} :
    letI := cwComplex hf
    mkBase f y ∈ skeletonLT (univ : Set (MappingCylinder f)) n ↔ y ∈ skeletonLT (univ : Set Y) n :=
  letI := cwComplex hf
  mem_skeletonLT_iff_of_map_eq (mapsTo_empty _ _) fun _ c ↦
    ⟨_, fun x _ ↦ (cwComplex_map_cellEquiv_symm_inl hf c x).symm⟩

end MappingCylinder

end TauCeti
