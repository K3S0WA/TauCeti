/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.ReducedSuspension
public import TauCeti.Topology.Homotopy.ReducedMappingCone.Pushout

/-!
# The CW structure on the reduced mapping cone of a cellular map

Let `X` and `Y` be Hausdorff based spaces with CW structures, let the basepoint `x₀` of `X` be a
`0`-cell, and let `f : X → Y` be a cellular based map: it carries each skeleton of `X` into the
skeleton of `Y` of the same dimension. The reduced mapping cone `C_f` is then a Hausdorff CW complex
(`TauCeti.BasedTopologicalSpace.reducedMappingCone.cwComplex`).

* Its `0`-cells are those of `Y`, and its `(n + 1)`-cells are the `(n + 1)`-cells of `Y` together
  with the `n`-cells of `X` other than the basepoint
  (`TauCeti.BasedTopologicalSpace.reducedMappingCone.cellEquivZero`,
  `TauCeti.BasedTopologicalSpace.reducedMappingCone.cellEquiv`).
* A cell of `Y` keeps its characteristic map, followed by the inclusion `Y → C_f`. The cell over an
  `n`-cell of `X` with characteristic map `φ` is the cone on it: its characteristic map sends `x` to
  the point at time `(x (Fin.last n) + 1) / 2` of the cone line through `φ (Fin.init x)`.
* `Y` is a subcomplex of `C_f` (`TauCeti.BasedTopologicalSpace.reducedMappingCone.subcomplex`),
  and its inclusion is cellular
  (`TauCeti.BasedTopologicalSpace.reducedMappingCone.mapsTo_incl_skeletonLT`).
* The basepoint of `C_f` is a `0`-cell
  (`TauCeti.BasedTopologicalSpace.reducedMappingCone.basepoint_mem_skeletonLT_one`), and `C_f` is
  finite when `X` and `Y` are
  (`TauCeti.BasedTopologicalSpace.reducedMappingCone.finite_cwComplex`).

The basepoint of `Y` is a `0`-cell as well, being the image of that of `X`. So the inclusion
`Y → C_f` satisfies the hypotheses on `f`, and its own mapping cone is again a CW complex. This is
the second step of the cofiber sequence `X → Y → C_f → ⋯`.

The structure is that of a pushout: `C_f` is obtained by gluing the cylinder `X × I` to `Y` along
`X × {0, 1} ∪ {x₀} × I`
(`TauCeti.BasedTopologicalSpace.reducedMappingCone.isPushout_attachingMap`), the cylinder is a CW
complex relative to this subspace (`TauCeti.ReducedSuspension.cylinderRelCWComplex`), and the gluing
map is cellular because `f` is.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, for cell
  attachments and mapping cones.
-/

public section

noncomputable section

universe u

open CategoryTheory Metric Set Topology Topology.RelCWComplex
open scoped unitInterval

namespace TauCeti.BasedTopologicalSpace.reducedMappingCone

variable {X Y : BasedTopologicalSpace.{u}} [T2Space X.carrier]
  [CWComplex (univ : Set X.carrier)]
  [hx₀ : Fact (X.basepoint ∈ skeletonLT (univ : Set X.carrier) 1)] {f : Hom X Y}

variable (f) in
/-- The reduced mapping cone is the pushout of the inclusion of `X × {0, 1} ∪ {x₀} × I`, read as the
base of the relative CW complex `X × I`, along the attaching map. -/
private theorem isPushout_relCWBaseInclusion :
    letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
    IsPushout (relCWBaseInclusion (univ : Set (X.carrier × I))) (TopCat.ofHom (attachingMap f))
      (TopCat.ofHom ((line f).comp ⟨fun p ↦ p.val.swap, by fun_prop⟩) :
        TopCat.of ↥(univ : Set (X.carrier × I)) ⟶ TopCat.of (reducedMappingCone f).carrier)
      (TopCat.ofHom (incl f).toContinuousMap) :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_attachingMap f).of_iso' (Iso.refl _) (TopCat.isoOfHomeo (Homeomorph.Set.univ _))
    (Iso.refl _) (Iso.refl _)
    -- All four squares have identities or the projection `univ → X × I` as vertical maps, so they
    -- commute pointwise by definition.
    (by ext; rfl) (by ext; rfl) (by ext; rfl) (by ext; rfl)

variable [T2Space Y.carrier] [CWComplex (univ : Set Y.carrier)]
  (hf : ∀ n : ℕ, MapsTo f (skeletonLT (univ : Set X.carrier) n)
    (skeletonLT (univ : Set Y.carrier) n))

include hf

/-- The attaching map of the reduced mapping cone of a cellular map is cellular. -/
private theorem attachingMap_mem_skeletonLT (n : ℕ)
    (c : letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
      cell (univ : Set (X.carrier × I)) n)
    (p : reducedSuspensionLocus X.carrier X.basepoint)
    (hp : letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
      p.val ∈ cellFrontier n c) :
    attachingMap f p ∈ (skeletonLT (univ : Set Y.carrier) n : Set Y.carrier) := by
  let := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  cases n with
  | zero => exact isEmptyElim c
  | succ n =>
    obtain ⟨c, rfl⟩ :=
      (ReducedSuspension.cylinderCellEquiv X.carrier X.basepoint n).symm.surjective c
    have hp' := cellFrontier_subset_closedCell _ _ hp
    rw [ReducedSuspension.cylinderRelCWComplex_closedCell_cylinderCellEquiv_symm] at hp'
    rw [attachingMap_apply]
    split_ifs
    · exact hf (n + 1) (closedCell_subset_skeletonLT n _ hp'.1)
    · rw [← f.map_basepoint_apply]
      exact skeletonLT_mono (by exact_mod_cast Nat.le_add_left 1 n)
        (hf 1 (by exact_mod_cast hx₀.out))

omit [CWComplex (univ : Set Y.carrier)] hf in
variable (f) in
/-- The reduced mapping cone of a based map from a CW complex based at a `0`-cell to a Hausdorff
space is Hausdorff. -/
instance t2Space : T2Space (reducedMappingCone f).carrier :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  have : T2Space (TopCat.of Y.carrier) := ‹_›
  (isPushout_relCWBaseInclusion f).t2Space

/-- **The reduced mapping cone of a cellular map is a CW complex.** Let `f : X → Y` be a based map
of CW complexes which carries skeleta into skeleta, and let the basepoint of `X` be a `0`-cell. The
cells of `C_f` are those of `Y` and, one dimension higher, those of `X` other than the basepoint
(`TauCeti.BasedTopologicalSpace.reducedMappingCone.cellEquiv`). -/
@[instance_reducible]
def cwComplex : CWComplex (univ : Set (reducedMappingCone f).carrier) :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLT (attachingMap_mem_skeletonLT hf)

/-- The cells of the reduced mapping cone are those of the target together with those of the
cylinder. -/
private def pushoutCellEquiv (n : ℕ) :
    letI := cwComplex hf
    letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
    cell (univ : Set (reducedMappingCone f).carrier) n ≃
      cell (univ : Set Y.carrier) n ⊕ cell (univ : Set (X.carrier × I)) n :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLTCellEquiv
    (attachingMap_mem_skeletonLT hf) n

/-- **The `0`-cells of the reduced mapping cone** are the `0`-cells of the target. -/
def cellEquivZero :
    letI := cwComplex hf
    cell (univ : Set (reducedMappingCone f).carrier) 0 ≃ cell (univ : Set Y.carrier) 0 :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (pushoutCellEquiv hf 0).trans (Equiv.sumEmpty _ _)

/-- **The cells of positive dimension of the reduced mapping cone.** The `(n + 1)`-cells of `C_f`
are the `(n + 1)`-cells of `Y` together with the `n`-cells of `X` whose open cell does not contain
the basepoint. -/
def cellEquiv (n : ℕ) :
    letI := cwComplex hf
    cell (univ : Set (reducedMappingCone f).carrier) (n + 1) ≃
      cell (univ : Set Y.carrier) (n + 1) ⊕
        {c : cell (univ : Set X.carrier) n // X.basepoint ∉ openCell n c} :=
  (pushoutCellEquiv hf (n + 1)).trans
    (Equiv.sumCongr (.refl _) (ReducedSuspension.cylinderCellEquiv X.carrier X.basepoint n))

private theorem cwComplex_map_pushoutCellEquiv_symm_inl {n : ℕ} (c : cell (univ : Set Y.carrier) n)
    (x : Fin n → ℝ) :
    letI := cwComplex hf
    RelCWComplex.map n ((pushoutCellEquiv hf n).symm (.inl c)) x =
      incl f (RelCWComplex.map n c x) :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLT_map_inl
    (attachingMap_mem_skeletonLT hf) n c x

/-- The characteristic map of a `0`-cell of the reduced mapping cone is that of the `0`-cell of the
target, followed by the inclusion. -/
@[simp]
theorem cwComplex_map_cellEquivZero_symm (c : cell (univ : Set Y.carrier) 0) (x : Fin 0 → ℝ) :
    letI := cwComplex hf
    RelCWComplex.map 0 ((cellEquivZero hf).symm c) x = incl f (RelCWComplex.map 0 c x) :=
  cwComplex_map_pushoutCellEquiv_symm_inl hf c x

/-- The characteristic map of a cell of the reduced mapping cone coming from the target is that of
the cell of the target, followed by the inclusion. -/
@[simp]
theorem cwComplex_map_cellEquiv_symm_inl {n : ℕ} (c : cell (univ : Set Y.carrier) (n + 1))
    (x : Fin (n + 1) → ℝ) :
    letI := cwComplex hf
    RelCWComplex.map (n + 1) ((cellEquiv hf n).symm (.inl c)) x =
      incl f (RelCWComplex.map (n + 1) c x) :=
  cwComplex_map_pushoutCellEquiv_symm_inl hf c x

/-- The open `0`-cells of the reduced mapping cone are the images of those of the target. -/
@[simp]
theorem cwComplex_openCell_cellEquivZero_symm (c : cell (univ : Set Y.carrier) 0) :
    letI := cwComplex hf
    openCell 0 ((cellEquivZero hf).symm c) = incl f '' openCell 0 c := by
  let := cwComplex hf
  rw [openCell, openCell, image_image]
  exact image_congr fun x _ ↦ cwComplex_map_cellEquivZero_symm hf c x

/-- The closed `0`-cells of the reduced mapping cone are the images of those of the target. -/
@[simp]
theorem cwComplex_closedCell_cellEquivZero_symm (c : cell (univ : Set Y.carrier) 0) :
    letI := cwComplex hf
    closedCell 0 ((cellEquivZero hf).symm c) = incl f '' closedCell 0 c := by
  let := cwComplex hf
  rw [closedCell, closedCell, image_image]
  exact image_congr fun x _ ↦ cwComplex_map_cellEquivZero_symm hf c x

/-- The open cells of the reduced mapping cone coming from the target are the images of the open
cells of the target. -/
@[simp]
theorem cwComplex_openCell_cellEquiv_symm_inl {n : ℕ} (c : cell (univ : Set Y.carrier) (n + 1)) :
    letI := cwComplex hf
    openCell (n + 1) ((cellEquiv hf n).symm (.inl c)) = incl f '' openCell (n + 1) c := by
  let := cwComplex hf
  rw [openCell, openCell, image_image]
  exact image_congr fun x _ ↦ cwComplex_map_cellEquiv_symm_inl hf c x

/-- The closed cells of the reduced mapping cone coming from the target are the images of the closed
cells of the target. -/
@[simp]
theorem cwComplex_closedCell_cellEquiv_symm_inl {n : ℕ} (c : cell (univ : Set Y.carrier) (n + 1)) :
    letI := cwComplex hf
    closedCell (n + 1) ((cellEquiv hf n).symm (.inl c)) = incl f '' closedCell (n + 1) c := by
  let := cwComplex hf
  rw [closedCell, closedCell, image_image]
  exact image_congr fun x _ ↦ cwComplex_map_cellEquiv_symm_inl hf c x

section Cone

variable {n : ℕ} (c : {c : cell (univ : Set X.carrier) n // X.basepoint ∉ openCell n c})

private theorem cwComplex_map_cellEquiv_symm_inr_eq {x : Fin (n + 1) → ℝ}
    (hx : x ∈ closedBall (0 : Fin (n + 1) → ℝ) 1) :
    letI := cwComplex hf
    RelCWComplex.map (n + 1) ((cellEquiv hf n).symm (.inr c)) x =
      line f (@RelCWComplex.map (X.carrier × I) _ _ _
        (ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint) (n + 1)
        ((ReducedSuspension.cylinderCellEquiv X.carrier X.basepoint n).symm c) x).swap :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLT_map_inr
    (attachingMap_mem_skeletonLT hf) (n + 1) _ ⟨x, hx⟩

/-- **The new cells of the reduced mapping cone are cones on the cells of the source.** The
characteristic map of the `(n + 1)`-cell over an `n`-cell of `X` with characteristic map `φ` sends
`x` to the point at time `(x (Fin.last n) + 1) / 2` of the cone line through `φ (Fin.init x)`. -/
@[simp]
theorem cwComplex_map_cellEquiv_symm_inr (x : closedBall (0 : Fin (n + 1) → ℝ) 1) :
    letI := cwComplex hf
    RelCWComplex.map (n + 1) ((cellEquiv hf n).symm (.inr c)) x =
      line f (projIcc 0 1 zero_le_one ((x.val (Fin.last n) + 1) / 2),
        RelCWComplex.map n c.val (Fin.init x.val)) := by
  rw [cwComplex_map_cellEquiv_symm_inr_eq hf c x.property,
    ReducedSuspension.cylinderRelCWComplex_map_cylinderCellEquiv_symm, Prod.swap_prod_mk]

/-- The open cell of the reduced mapping cone over an `n`-cell of `X` consists of the cone lines
through its open cell, without their ends. -/
@[simp]
theorem cwComplex_openCell_cellEquiv_symm_inr :
    letI := cwComplex hf
    openCell (n + 1) ((cellEquiv hf n).symm (.inr c)) =
      line f '' (Ioo 0 1 ×ˢ openCell n c.val) := by
  let := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  let := cwComplex hf
  rw [← image_swap_prod,
    ← ReducedSuspension.cylinderRelCWComplex_openCell_cylinderCellEquiv_symm c, openCell, openCell,
    image_image, image_image]
  exact image_congr fun x hx ↦
    cwComplex_map_cellEquiv_symm_inr_eq hf c (ball_subset_closedBall hx)

/-- The closed cell of the reduced mapping cone over an `n`-cell of `X` consists of the cone lines
through its closed cell. -/
@[simp]
theorem cwComplex_closedCell_cellEquiv_symm_inr :
    letI := cwComplex hf
    closedCell (n + 1) ((cellEquiv hf n).symm (.inr c)) =
      line f '' (univ ×ˢ closedCell n c.val) := by
  let := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  let := cwComplex hf
  rw [← image_swap_prod,
    ← ReducedSuspension.cylinderRelCWComplex_closedCell_cylinderCellEquiv_symm c, closedCell,
    closedCell, image_image, image_image]
  exact image_congr fun x hx ↦ cwComplex_map_cellEquiv_symm_inr_eq hf c hx

end Cone

/-- **The target is a subcomplex of the reduced mapping cone.** -/
def subcomplex :
    letI := cwComplex hf
    CWComplex.Subcomplex (univ : Set (reducedMappingCone f).carrier) :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLTSubcomplex
    (attachingMap_mem_skeletonLT hf)

@[simp]
theorem coe_subcomplex :
    letI := cwComplex hf
    (subcomplex hf : Set (reducedMappingCone f).carrier) = range (incl f) :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_relCWBaseInclusion f).coe_cwComplexOfMapsToSkeletonLTSubcomplex
    (attachingMap_mem_skeletonLT hf)

/-- Every `0`-cell of the reduced mapping cone lies in the target. -/
@[simp]
theorem subcomplex_I_zero :
    letI := cwComplex hf
    (subcomplex hf).I 0 = univ := by
  let := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  refine ((isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLTSubcomplex_I
    (attachingMap_mem_skeletonLT hf) 0).trans ?_
  exact (cellEquivZero hf).symm.surjective.range_eq

/-- The `(n + 1)`-cells of the target, as a subcomplex of the reduced mapping cone, are the first
summand of `TauCeti.BasedTopologicalSpace.reducedMappingCone.cellEquiv`. -/
@[simp]
theorem subcomplex_I_succ (n : ℕ) :
    letI := cwComplex hf
    (subcomplex hf).I (n + 1) = range fun c ↦ (cellEquiv hf n).symm (.inl c) :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_relCWBaseInclusion f).cwComplexOfMapsToSkeletonLTSubcomplex_I
    (attachingMap_mem_skeletonLT hf) (n + 1)

/-- **The inclusion of the target into the reduced mapping cone is cellular.** -/
theorem mapsTo_incl_skeletonLT (n : ℕ∞) :
    letI := cwComplex hf
    MapsTo (incl f) (skeletonLT (univ : Set Y.carrier) n)
      (skeletonLT (univ : Set (reducedMappingCone f).carrier) n) :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  (isPushout_relCWBaseInclusion f).mapsTo_skeletonLT_cwComplexOfMapsToSkeletonLT
    (attachingMap_mem_skeletonLT hf) n

/-- **The basepoint of the reduced mapping cone is a `0`-cell.** -/
theorem basepoint_mem_skeletonLT_one :
    letI := cwComplex hf
    (reducedMappingCone f).basepoint ∈
      skeletonLT (univ : Set (reducedMappingCone f).carrier) 1 := by
  let := cwComplex hf
  rw [← (incl f).map_basepoint_apply, ← f.map_basepoint_apply]
  exact mapsTo_incl_skeletonLT hf 1 (by exact_mod_cast hf 1 (by exact_mod_cast hx₀.out))

/-- The reduced mapping cone of a cellular map of finite CW complexes is a finite CW complex. -/
theorem finite_cwComplex [RelCWComplex.Finite (univ : Set X.carrier)]
    [RelCWComplex.Finite (univ : Set Y.carrier)] :
    letI := cwComplex hf
    RelCWComplex.Finite (univ : Set (reducedMappingCone f).carrier) :=
  letI := ReducedSuspension.cylinderRelCWComplex X.carrier X.basepoint
  have := ReducedSuspension.finite_cylinderRelCWComplex (X := X.carrier) (x₀ := X.basepoint)
  (isPushout_relCWBaseInclusion f).finite_cwComplexOfMapsToSkeletonLT
    (attachingMap_mem_skeletonLT hf)

end TauCeti.BasedTopologicalSpace.reducedMappingCone
