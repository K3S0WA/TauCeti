/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Homotopy.PointedHomotopyCat.SmashMonoidal
public import TauCeti.Topology.CWComplex.Classical.Sigma
public import Mathlib.CategoryTheory.Monoidal.CommComon_

/-!
# Spaces with a disjoint basepoint in the smash product

Let `X₊` be the space `X` with a disjoint basepoint added. For a Hausdorff CW complex `X` it is a
pointed CW complex. This file relates it to the smash product of pointed CW complexes, in which
products carry the compactly generated topology:

* `X₊ ∧ Y₊ ≅ k(X × Y)₊`;
* the reduced diagonal `X₊ → X₊ ∧ X₊` and the map `X₊ → S⁰` which sends `X` to the point other
  than the basepoint make `X₊` a cocommutative comonoid in the pointed homotopy category of CW
  complexes, and every continuous map `X → Y` induces a map of comonoids `X₊ → Y₊`.

For a multiplicative cohomology theory these give the cross products and the cup products on the
cohomology of spaces without basepoint.

## Main declarations

* `TauCeti.BasedTopologicalSpace.isPointedCW_addBasepoint`: the CW structure on `X₊`;
* `TauCeti.PointedCWHomotopyCat.addBasepointTensorIso`: the isomorphism `X₊ ∧ Y₊ ≅ k(X × Y)₊`;
* the instances `ComonObj` and `IsCommComonObj` for `X₊`, and `IsComonHom` for `X₊ → Y₊`;
* `TauCeti.PointedCWHomotopyCat.comul_comp_addBasepointFst_tensorHom_addBasepointSnd`: the
  isomorphism in terms of the comultiplication of `k(X × Y)₊` and the two projections.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0 (smash products).
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory Set Topology Topology.RelCWComplex

namespace TauCeti

namespace BasedTopologicalSpace

variable {X Y : TopCat.{u}}

/-- The based map `X₊ → S⁰` which sends `X` to the point of `S⁰` other than the basepoint. -/
def addBasepointCounit (X : TopCat.{u}) : Hom (addBasepoint.obj X) (sphere 0) :=
  ⟨⟨Sum.elim (fun _ ↦ (sphere 0).basepoint) fun _ ↦ sphereZeroPoint, by fun_prop⟩, rfl⟩

lemma addBasepointCounit_inr (x : X) : addBasepointCounit X (Sum.inr x) = sphereZeroPoint :=
  (rfl)

lemma addBasepoint_map_inr (f : X ⟶ Y) (x : X) :
    DFunLike.coe (F := Hom (addBasepoint.obj X) (addBasepoint.obj Y)) (addBasepoint.map f)
      (Sum.inr x) = Sum.inr (f x) :=
  rfl

/-- Based maps out of `X₊` agree if they agree on `X`. -/
lemma addBasepoint_hom_ext {Z : BasedTopologicalSpace.{u}} {f g : Hom (addBasepoint.obj X) Z}
    (h : ∀ x : X, f (Sum.inr x) = g (Sum.inr x)) : f = g :=
  DFunLike.ext _ _ fun
    | .inl _ => f.map_basepoint_apply.trans g.map_basepoint_apply.symm
    | .inr x => h x

/-- The map `X₊ → S⁰` is natural in `X`. -/
@[simp]
lemma addBasepointCounit_comp_addBasepoint_map (f : X ⟶ Y) :
    (addBasepointCounit Y).comp (addBasepoint.map f) = addBasepointCounit X :=
  addBasepoint_hom_ext fun x ↦ by
    rw [Hom.comp_apply, addBasepoint_map_inr, addBasepointCounit_inr, addBasepointCounit_inr]

/-- The map `X₊ → S⁰` is a counit for the reduced diagonal of `X₊`. -/
lemma sphereZeroLeft_comp_map_addBasepointCounit_comp_diagonal
    [UCompactlyGeneratedSpace.{u} (addBasepoint.obj X).carrier] :
    (smash.sphereZeroLeft (addBasepoint.obj X)).comp
        ((smash.map (addBasepointCounit X) (Hom.id _)).comp (smash.diagonal _)) = Hom.id _ :=
  addBasepoint_hom_ext fun x ↦ by
    rw [Hom.comp_apply, Hom.comp_apply, smash.diagonal_apply, smash.map_mk,
      addBasepointCounit_inr, smash.sphereZeroLeft_mk]

private lemma mem_skeletonLT_one (x : PUnit.{u + 1}) :
    x ∈ skeletonLT (univ : Set PUnit.{u + 1}) 1 := by
  obtain ⟨n, -, e, he⟩ := CWComplex.mem_skeletonLT_iff.1
    ((CWComplex.skeletonLT_top (C := univ)).symm.subset (mem_univ x))
  match n, e with
  | 0, e => exact CWComplex.mem_skeletonLT_iff.2 ⟨0, by simp, e, he⟩

/-- The two summands of `X₊`, a point and `X`. -/
private def addBasepointFamily (X : TopCat.{u}) : ULift.{u} Bool → TopCat.{u}
  | ⟨true⟩ => .of PUnit
  | ⟨false⟩ => X

/-- The space `X₊` is the disjoint union of its two summands. -/
private def addBasepointHomeomorph (X : TopCat.{u}) :
    (Σ b, addBasepointFamily X b) ≃ₜ (addBasepoint.obj X).carrier where
  toFun
    | ⟨⟨true⟩, x⟩ => .inl x
    | ⟨⟨false⟩, x⟩ => .inr x
  invFun := Sum.elim (fun x ↦ ⟨⟨true⟩, x⟩) fun x ↦ ⟨⟨false⟩, x⟩
  left_inv
    | ⟨⟨true⟩, _⟩ => rfl
    | ⟨⟨false⟩, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl
  continuous_toFun := continuous_sigma fun
    | ⟨true⟩ => continuous_inl
    | ⟨false⟩ => continuous_inr
  continuous_invFun := (continuous_sigmaMk (σ := fun b ↦ addBasepointFamily X b)
    (i := ⟨true⟩)).sumElim (continuous_sigmaMk (σ := fun b ↦ addBasepointFamily X b)
      (i := ⟨false⟩))

/-- **The space `X₊` with a disjoint basepoint of a Hausdorff CW complex `X` is a pointed CW
complex.** -/
lemma isPointedCW_addBasepoint (X : TopCat.{u}) [T2Space X] [CWComplex (univ : Set X)] :
    isPointedCW (addBasepoint.obj X) := by
  have : ∀ b, T2Space (addBasepointFamily X b) := fun
    | ⟨true⟩ => (inferInstance : T2Space PUnit)
    | ⟨false⟩ => ‹T2Space X›
  let _ : ∀ b, CWComplex (univ : Set (addBasepointFamily X b)) := fun
    | ⟨true⟩ => (inferInstance : CWComplex (univ : Set PUnit))
    | ⟨false⟩ => ‹CWComplex (univ : Set X)›
  let Y : BasedTopologicalSpace.{u} := ⟨Σ b, addBasepointFamily X b, ⟨⟨true⟩, PUnit.unit⟩⟩
  have hY : isPointedCW Y := (isPointedCW_iff Y).2
    ⟨inferInstanceAs (T2Space (Σ b, addBasepointFamily X b)), CWComplex.sigmaUniv,
      CWComplex.mk_mem_skeletonLT_sigmaUniv.2 (mem_skeletonLT_one PUnit.unit :)⟩
  exact isPointedCW_of_homeomorph hY (addBasepointHomeomorph X) rfl

/-! ### The smash product of `X₊` and `Y₊` -/

/-- The function `(x, y) ↦ (x, y)` on `X₊ × Y₊`, with value the basepoint if `x` or `y` is one. -/
private def addBasepointPair (X Y : TopCat.{u}) : (addBasepoint.obj X).carrier →
    (addBasepoint.obj Y).carrier → (addBasepoint.obj (TopCat.of (KelleyProd X Y))).carrier
  | .inr x, .inr y => .inr (KelleyProd.mk x y)
  | _, _ => .inl PUnit.unit

private lemma continuous_addBasepointPair (X Y : TopCat.{u}) :
    Continuous fun p : KelleyProd (addBasepoint.obj X).carrier (addBasepoint.obj Y).carrier ↦
      addBasepointPair X Y p.1 p.2 := by
  -- The points with both coordinates in `X` and `Y` form an open and closed subspace `W`, which is
  -- therefore compactly generated, and the map is constant off `W`.
  let W : Set (KelleyProd (addBasepoint.obj X).carrier (addBasepoint.obj Y).carrier) :=
    (fun p ↦ p.1) ⁻¹' range Sum.inr ∩ (fun p ↦ p.2) ⁻¹' range Sum.inr
  have hW : IsClopen W := (isClopen_range_inr.preimage KelleyProd.continuous_fst).inter
    (isClopen_range_inr.preimage KelleyProd.continuous_snd)
  have : UCompactlyGeneratedSpace.{u} W := hW.isClosed.uCompactlyGeneratedSpace
  choose f hf using fun w : W ↦ w.property.1
  choose g hg using fun w : W ↦ w.property.2
  have hf' : Continuous f := IsEmbedding.inr.continuous_iff.2
    ((KelleyProd.continuous_fst.comp continuous_subtypeVal).congr fun w ↦ (hf w).symm)
  have hg' : Continuous g := IsEmbedding.inr.continuous_iff.2
    ((KelleyProd.continuous_snd.comp continuous_subtypeVal).congr fun w ↦ (hg w).symm)
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases hp : p ∈ W
  · refine ContinuousOn.continuousAt (s := W) (continuousOn_iff_continuous_domRestrict.2 ?_)
      (hW.isOpen.mem_nhds hp)
    refine (continuous_inr.comp (KelleyProd.continuous_mk hf' hg')).congr fun w ↦ ?_
    exact congrArg₂ (addBasepointPair X Y) (hf w) (hg w)
  · refine ContinuousAt.congr
      (continuousAt_const : ContinuousAt (fun _ ↦ Sum.inl PUnit.unit) p)
      (Filter.eventually_of_mem (hW.compl.isOpen.mem_nhds hp) fun q hq ↦ ?_)
    obtain ⟨x | x, y | y⟩ := q
    · rfl
    · rfl
    · rfl
    · exact (hq ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩).elim

/-- Based maps out of `X₊ ∧ Y₊` agree if they agree on the points `x ∧ y` for `x` in `X` and `y`
in `Y`. -/
lemma smash_addBasepoint_hom_ext {Z : BasedTopologicalSpace.{u}}
    {f g : Hom (smash (addBasepoint.obj X) (addBasepoint.obj Y)) Z}
    (h : ∀ (x : X) (y : Y), f (smash.mk (Sum.inr x) (Sum.inr y)) =
      g (smash.mk (Sum.inr x) (Sum.inr y))) : f = g :=
  smash.hom_ext fun
    | .inl _, y => (congrArg f (smash.mk_basepoint_left y)).trans <|
        f.map_basepoint_apply.trans <| g.map_basepoint_apply.symm.trans
          (congrArg g (smash.mk_basepoint_left y).symm)
    | .inr _, .inl _ => (congrArg f (smash.mk_basepoint_right _)).trans <|
        f.map_basepoint_apply.trans <| g.map_basepoint_apply.symm.trans
          (congrArg g (smash.mk_basepoint_right _).symm)
    | .inr x, .inr y => h x y

/-- The based map `X₊ ∧ Y₊ → k(X × Y)₊`, `x ∧ y ↦ (x, y)`. -/
def addBasepointSmash (X Y : TopCat.{u}) :
    Hom (smash (addBasepoint.obj X) (addBasepoint.obj Y))
      (addBasepoint.obj (TopCat.of (KelleyProd X Y))) :=
  smash.lift (addBasepointPair X Y) (continuous_addBasepointPair X Y) (fun _ ↦ rfl)
    (by rintro (_ | _) <;> rfl)

@[simp]
lemma addBasepointSmash_mk (x : X) (y : Y) :
    addBasepointSmash X Y (smash.mk (Sum.inr x) (Sum.inr y)) = Sum.inr (KelleyProd.mk x y) :=
  smash.lift_mk (addBasepointPair X Y) _ _ _ _ _

/-- The based map `k(X × Y)₊ → X₊ ∧ Y₊`, `(x, y) ↦ x ∧ y`, inverse to
`TauCeti.BasedTopologicalSpace.addBasepointSmash`. -/
def addBasepointSmashInv (X Y : TopCat.{u}) :
    Hom (addBasepoint.obj (TopCat.of (KelleyProd X Y)))
      (smash (addBasepoint.obj X) (addBasepoint.obj Y)) :=
  ⟨⟨Sum.elim (fun _ ↦ (smash _ _).basepoint) fun p ↦ smash.mk (Sum.inr p.1) (Sum.inr p.2),
    continuous_const.sumElim (smash.continuous_mk (continuous_inr.comp KelleyProd.continuous_fst)
      (continuous_inr.comp KelleyProd.continuous_snd))⟩, rfl⟩

lemma addBasepointSmashInv_inr (p : KelleyProd X Y) :
    addBasepointSmashInv X Y (Sum.inr p) = smash.mk (Sum.inr p.1) (Sum.inr p.2) :=
  (rfl)

@[simp]
lemma addBasepointSmash_comp_addBasepointSmashInv :
    (addBasepointSmash X Y).comp (addBasepointSmashInv X Y) = Hom.id _ :=
  addBasepoint_hom_ext fun p ↦ by
    rw [Hom.comp_apply, addBasepointSmashInv_inr, addBasepointSmash_mk, Hom.id_apply]
    -- Both sides are the point `(p.1, p.2)` of `X × Y`.
    rfl

@[simp]
lemma addBasepointSmashInv_comp_addBasepointSmash :
    (addBasepointSmashInv X Y).comp (addBasepointSmash X Y) = Hom.id _ :=
  smash_addBasepoint_hom_ext fun x y ↦ by
    rw [Hom.comp_apply, addBasepointSmash_mk, addBasepointSmashInv_inr, Hom.id_apply]
    -- The projections of the point `(x, y)` are `x` and `y`.
    rfl

/-- If `X₊` and `Y₊` are pointed CW complexes, then so is `k(X × Y)₊`. -/
lemma isPointedCW_addBasepoint_kelleyProd (hX : isPointedCW (addBasepoint.obj X))
    (hY : isPointedCW (addBasepoint.obj Y)) :
    isPointedCW (addBasepoint.obj (TopCat.of (KelleyProd X Y))) :=
  isPointedCW_of_homeomorph (isPointedCW_smash hX hY)
    { toFun := addBasepointSmash X Y
      invFun := addBasepointSmashInv X Y
      left_inv p := by
        rw [← Hom.comp_apply, addBasepointSmashInv_comp_addBasepointSmash, Hom.id_apply]
      right_inv p := by
        rw [← Hom.comp_apply, addBasepointSmash_comp_addBasepointSmashInv, Hom.id_apply]
      continuous_toFun := map_continuous _
      continuous_invFun := map_continuous _ } (Hom.map_basepoint_apply _)

/-- The projections `k(X × Y) → X` and `k(X × Y) → Y` give the map `k(X × Y)₊ → X₊ ∧ Y₊`. -/
lemma map_addBasepoint_map_comp_diagonal
    [UCompactlyGeneratedSpace.{u} (addBasepoint.obj (TopCat.of (KelleyProd X Y))).carrier] :
    (smash.map (addBasepoint.map (TopCat.ofHom ⟨_, KelleyProd.continuous_fst⟩))
        (addBasepoint.map (TopCat.ofHom ⟨_, KelleyProd.continuous_snd⟩))).comp (smash.diagonal _) =
      addBasepointSmashInv X Y :=
  addBasepoint_hom_ext fun p ↦ by
    rw [Hom.comp_apply, smash.diagonal_apply, smash.map_mk, addBasepointSmashInv_inr]
    -- The maps `X₊ → Y₊` are evaluated at points of `X`.
    rfl

end BasedTopologicalSpace

namespace PointedCWHomotopyCat

open BasedTopologicalSpace

attribute [local instance] ComonObj.instTensorUnit

variable {X Y : TopCat.{u}} {hX : isPointedCW (addBasepoint.obj X)}
  {hY : isPointedCW (addBasepoint.obj Y)}

private lemma diagonal_counit :
    diagonal (of _ hX) ≫ homMk (hY := isPointedCW_sphere 0) (addBasepointCounit X) ▷ of _ hX =
      (λ_ (of _ hX)).inv := by
  have : UCompactlyGeneratedSpace.{u} (addBasepoint.obj X).carrier := hX.uCompactlyGeneratedSpace
  refine (Iso.eq_comp_inv (λ_ (of _ hX))).2 ?_ |>.trans (Category.id_comp _)
  rw [diagonal_of, homMk_whiskerRight, leftUnitor_hom_of]
  exact (congrArg (· ≫ _) (homMk_comp _ _).symm).trans <| (homMk_comp _ _).symm.trans <|
    (congrArg _ sphereZeroLeft_comp_map_addBasepointCounit_comp_diagonal).trans (homMk_id hX)

/-- For a space `X` whose space `X₊` with a disjoint basepoint is a pointed CW complex, `X₊` is a
**comonoid for the smash product**, with the reduced diagonal and the map `X₊ → S⁰`. -/
@[simps] instance : ComonObj (of (addBasepoint.obj X) hX) where
  counit := homMk (hY := isPointedCW_sphere 0) (addBasepointCounit X)
  comul := diagonal _
  counit_comul := by exact diagonal_counit
  comul_counit := by
    rw [← diagonal_braiding, Category.assoc, ← BraidedCategory.braiding_naturality_left,
      ← Category.assoc]
    exact (congrArg (· ≫ _) diagonal_counit).trans (leftUnitor_inv_braiding _)
  comul_assoc := (diagonal_whiskerRight_associator _).symm

instance : IsCommComonObj (of (addBasepoint.obj X) hX) where
  comul_comm := diagonal_braiding _

/-- A continuous map `X → Y` induces a map of comonoids `X₊ → Y₊`. -/
instance (f : X ⟶ Y) : IsComonHom (homMk (hX := hX) (hY := hY) (addBasepoint.map f)) where
  hom_counit := by
    rw [counit_def, ← homMk_comp, addBasepointCounit_comp_addBasepoint_map]
    -- The counit of `X₊` is the class of `addBasepointCounit X`.
    rfl
  hom_comul := diagonal_naturality _

/-- The first projection `k(X × Y)₊ → X₊`. -/
@[expose] def addBasepointFst (hX : isPointedCW (addBasepoint.obj X))
    (hY : isPointedCW (addBasepoint.obj Y)) :
    of _ (isPointedCW_addBasepoint_kelleyProd hX hY) ⟶ of _ hX :=
  homMk (addBasepoint.map (TopCat.ofHom ⟨_, KelleyProd.continuous_fst⟩))

/-- The second projection `k(X × Y)₊ → Y₊`. -/
@[expose] def addBasepointSnd (hX : isPointedCW (addBasepoint.obj X))
    (hY : isPointedCW (addBasepoint.obj Y)) :
    of _ (isPointedCW_addBasepoint_kelleyProd hX hY) ⟶ of _ hY :=
  homMk (addBasepoint.map (TopCat.ofHom ⟨_, KelleyProd.continuous_snd⟩))

instance : IsComonHom (addBasepointFst hX hY) :=
  inferInstanceAs (IsComonHom (homMk (addBasepoint.map _)))

instance : IsComonHom (addBasepointSnd hX hY) :=
  inferInstanceAs (IsComonHom (homMk (addBasepoint.map _)))

/-- The isomorphism `X₊ ∧ Y₊ ≅ k(X × Y)₊`. -/
@[expose, simps!]
def addBasepointTensorIso (hX : isPointedCW (addBasepoint.obj X))
    (hY : isPointedCW (addBasepoint.obj Y)) :
    of _ hX ⊗ of _ hY ≅ of _ (isPointedCW_addBasepoint_kelleyProd hX hY) :=
  isoMk (addBasepointSmash X Y) (addBasepointSmashInv X Y)
    addBasepointSmashInv_comp_addBasepointSmash addBasepointSmash_comp_addBasepointSmashInv

/-- The reduced diagonal of `k(X × Y)₊` followed by the two projections is the inverse of
`X₊ ∧ Y₊ ≅ k(X × Y)₊`. -/
lemma comul_comp_addBasepointFst_tensorHom_addBasepointSnd :
    ComonObj.comul ≫ (addBasepointFst hX hY ⊗ₘ addBasepointSnd hX hY) =
      (addBasepointTensorIso hX hY).inv := by
  have := (isPointedCW_addBasepoint_kelleyProd hX hY).uCompactlyGeneratedSpace
  rw [comul_def, diagonal_of]
  exact (congrArg (_ ≫ ·) (homMk_tensorHom_homMk _ _)).trans <| (homMk_comp _ _).symm.trans
    (congrArg _ map_addBasepoint_map_comp_diagonal)

/-- The map `X₊ → k(X × X)₊` given by the diagonal of `X`. -/
@[expose] def addBasepointDiag (hX : isPointedCW (addBasepoint.obj X))
    [UCompactlyGeneratedSpace.{u} X] :
    of _ hX ⟶ of _ (isPointedCW_addBasepoint_kelleyProd hX hX) :=
  homMk (addBasepoint.map (TopCat.ofHom ⟨fun x ↦ KelleyProd.mk x x,
    KelleyProd.continuous_mk continuous_id continuous_id⟩))

instance [UCompactlyGeneratedSpace.{u} X] : IsComonHom (addBasepointDiag hX) :=
  inferInstanceAs (IsComonHom (homMk (addBasepoint.map _)))

@[reassoc (attr := simp)]
lemma addBasepointDiag_fst [UCompactlyGeneratedSpace.{u} X] :
    addBasepointDiag hX ≫ addBasepointFst hX hX = 𝟙 _ :=
  (homMk_comp _ _).symm.trans <| (congrArg _ (addBasepoint.map_comp _ _).symm).trans <|
    (congrArg _ (addBasepoint.map_id X)).trans (homMk_id hX)

@[reassoc (attr := simp)]
lemma addBasepointDiag_snd [UCompactlyGeneratedSpace.{u} X] :
    addBasepointDiag hX ≫ addBasepointSnd hX hX = 𝟙 _ :=
  (homMk_comp _ _).symm.trans <| (congrArg _ (addBasepoint.map_comp _ _).symm).trans <|
    (congrArg _ (addBasepoint.map_id X)).trans (homMk_id hX)

end PointedCWHomotopyCat

end TauCeti
