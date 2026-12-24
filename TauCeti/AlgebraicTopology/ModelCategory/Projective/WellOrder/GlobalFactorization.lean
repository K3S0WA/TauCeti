/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Reindex

/-!
# Global factorizations from recursion on a well-order

A diagram on `J` is extended to `WithTop J` by its colimit. The recursive interval
factorizations then glue on the strict interval below the new top, which is order-isomorphic
to `J`. The intermediate diagram and both factorization maps are exposed separately so their
relative-latching and levelwise classes can be identified at each stage.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder

open SmallObject SuccStruct FactorizationOn

noncomputable section

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The object of the colimit-extended diagram at an index of `WithTop J`. -/
@[implicit_reducible]
def withTopObj (X : J ⥤ C) [HasColimit X] : WithTop J → C :=
  WithTop.recTopCoe (colimit X) X.obj

/-- A map of the colimit-extended diagram between two indices of `WithTop J`. -/
@[implicit_reducible]
def withTopDiagramMap (X : J ⥤ C) [HasColimit X] {i j : WithTop J} (f : i ⟶ j) :
    withTopObj X i ⟶ withTopObj X j := by
  induction i using WithTop.recTopCoe with
  | top =>
    induction j using WithTop.recTopCoe with
    | top => exact 𝟙 _
    | coe j => exact (not_le_of_gt (WithTop.coe_lt_top j) (leOfHom f)).elim
  | coe i =>
    induction j using WithTop.recTopCoe with
    | top => exact colimit.ι X i
    | coe j => exact X.map (homOfLE (WithTop.coe_le_coe.1 (leOfHom f)))

/-- Composition of maps in the colimit-extended diagram. -/
lemma withTopDiagramMap_comp (X : J ⥤ C) [HasColimit X] {i j k : WithTop J}
    (f : i ⟶ j) (g : j ⟶ k) : withTopDiagramMap X (f ≫ g) =
      withTopDiagramMap X f ≫ withTopDiagramMap X g := by
  induction i using WithTop.recTopCoe with
  | top =>
    induction j using WithTop.recTopCoe with
    | top =>
      induction k using WithTop.recTopCoe with
      | top =>
        change 𝟙 _ = 𝟙 _ ≫ 𝟙 _
        simp
      | coe k => exact (not_le_of_gt (WithTop.coe_lt_top k) (leOfHom g)).elim
    | coe j => exact (not_le_of_gt (WithTop.coe_lt_top j) (leOfHom f)).elim
  | coe i =>
    induction j using WithTop.recTopCoe with
    | top =>
      induction k using WithTop.recTopCoe with
      | top =>
        change colimit.ι X i = colimit.ι X i ≫ 𝟙 _
        simp
      | coe k => exact (not_le_of_gt (WithTop.coe_lt_top k) (leOfHom g)).elim
    | coe j =>
      induction k using WithTop.recTopCoe with
      | top =>
        -- The two maps to the new top are the cocone legs.
        change colimit.ι X i = X.map (homOfLE (WithTop.coe_le_coe.1 (leOfHom f))) ≫
          colimit.ι X j
        exact (colimit.w X _).symm
      | coe k =>
        -- The coe/coe/coe branch is functoriality of the original diagram.
        change X.map (homOfLE (WithTop.coe_le_coe.1 (leOfHom (f ≫ g)))) =
          X.map (homOfLE (WithTop.coe_le_coe.1 (leOfHom f))) ≫
            X.map (homOfLE (WithTop.coe_le_coe.1 (leOfHom g)))
        rw [← X.map_comp]
        congr 1

/-- Extend a diagram to `WithTop J` by its colimit at the new top. -/
@[implicit_reducible]
def withTopDiagram (X : J ⥤ C) [HasColimit X] : WithTop J ⥤ C where
  obj := withTopObj X
  map := withTopDiagramMap X
  map_id i := by
    induction i using WithTop.recTopCoe with
    | top => rfl
    | coe i =>
      -- The coe/coe branch is the original diagram map.
      change X.map (homOfLE (le_refl i)) = 𝟙 _
      convert X.map_id i
  map_comp f g := withTopDiagramMap_comp X f g

/-- Extend a natural transformation by the induced map on colimits. -/
@[implicit_reducible]
def withTopMap {X Y : J ⥤ C} (φ : X ⟶ Y) [HasColimit X] [HasColimit Y] :
    withTopDiagram X ⟶ withTopDiagram Y where
  app j := by
    induction j using WithTop.recTopCoe with
    | top => exact colimMap φ
    | coe j => exact φ.app j
  naturality {i j} f := by
    induction i using WithTop.recTopCoe with
    | top =>
      induction j using WithTop.recTopCoe with
      | top =>
        obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
        unfold withTopDiagram
        change 𝟙 _ ≫ colimMap φ = colimMap φ ≫ 𝟙 _
        simp
      | coe j => exact (not_le_of_gt (WithTop.coe_lt_top j) (leOfHom f)).elim
    | coe i =>
      induction j using WithTop.recTopCoe with
      | top =>
        -- Cocone naturality is exactly the top naturality square.
        change colimit.ι X i ≫ colimMap φ = φ.app i ≫ colimit.ι Y i
        simp
      | coe j =>
        -- The coe/coe branch is naturality of the original transformation.
        change X.map (homOfLE (WithTop.coe_le_coe.1 (leOfHom f))) ≫ φ.app j =
          φ.app i ≫ Y.map (homOfLE (WithTop.coe_le_coe.1 (leOfHom f)))
        exact φ.naturality _

@[simp] lemma withTopDiagram_obj_coe (X : J ⥤ C) [HasColimit X] (j : J) :
    (withTopDiagram X).obj (j : WithTop J) = X.obj j := rfl

@[simp] lemma withTopMap_app_coe {X Y : J ⥤ C} (φ : X ⟶ Y) [HasColimit X]
    [HasColimit Y] (j : J) : (withTopMap φ).app (j : WithTop J) = φ.app j := rfl

/-- The closed interval below the new top is order-isomorphic to `WithTop J`. -/
@[implicit_reducible]
def withTopIicTopIso : Set.Iic (⊤ : WithTop J) ≃o WithTop J where
  toFun i := i.val
  invFun j := ⟨j, by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {_ _} := Iff.rfl

/-- Inclusion of a well order as an initial segment of its `WithTop` completion. -/
@[implicit_reducible]
def withTopInitialSeg : J ≤i WithTop J where
  toFun j := (j : WithTop J)
  inj' _ _ h := WithTop.coe_inj.1 h
  map_rel_iff' := WithTop.coe_lt_coe
  mem_range_of_rel' x k h := by
    induction k using WithTop.recTopCoe with
    | top => exact (not_le_of_gt (WithTop.coe_lt_top x) h.le).elim
    | coe k => exact ⟨k, rfl⟩

variable {X Y : J ⥤ C} (φ : X ⟶ Y) {I J' : MorphismProperty C}

/-- The compatible family of factorizations on all closed initial intervals. -/
@[implicit_reducible]
def recursiveSection [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : (factorizationPresheaf (withTopMap φ)).sections := by
  let _ := WellFoundedLT.toOrderBot (WithTop J)
  let _ := SuccOrder.ofLinearWellFoundedLT (WithTop J)
  exact FactorizationOn.transfiniteSection (φ := withTopMap φ) (I := I) (J' := J')

/-- The recursive intermediate diagram on `WithTop J`. -/
@[implicit_reducible]
def recursiveWithTopZ [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : WithTop J ⥤ C :=
  withTopIicTopIso.symm.equivalence.functor ⋙
    ((recursiveSection φ (I := I) (J' := J')).val (op ⊤)).Z

/-- The first recursive factorization map on `WithTop J`. -/
@[implicit_reducible]
def recursiveWithTopI [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : withTopDiagram X ⟶ recursiveWithTopZ φ (I := I) (J' := J') := by
  let d := (recursiveSection φ (I := I) (J' := J')).val (op ⊤)
  exact
    { app j := d.i.app (withTopIicTopIso.symm j)
      naturality {i j} f := by
        -- Reindexing the top interval only removes the subtype wrapper.
        change (withTopDiagram X).map f ≫ d.i.app (withTopIicTopIso.symm j) =
          d.i.app (withTopIicTopIso.symm i) ≫
            (withTopIicTopIso.symm.equivalence.functor ⋙ d.Z).map f
        exact d.i.naturality (withTopIicTopIso.symm.monotone.functor.map f) }

/-- The second recursive factorization map on `WithTop J`. -/
@[implicit_reducible]
def recursiveWithTopP [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : recursiveWithTopZ φ (I := I) (J' := J') ⟶ withTopDiagram Y := by
  let d := (recursiveSection φ (I := I) (J' := J')).val (op ⊤)
  exact
    { app j := d.p.app (withTopIicTopIso.symm j)
      naturality {i j} f := by
        -- Reindexing the top interval only removes the subtype wrapper.
        change (withTopIicTopIso.symm.equivalence.functor ⋙ d.Z).map f ≫
            d.p.app (withTopIicTopIso.symm j) =
          d.p.app (withTopIicTopIso.symm i) ≫ (withTopDiagram Y).map f
        exact d.p.naturality (withTopIicTopIso.symm.monotone.functor.map f) }

@[simp] lemma recursiveWithTopI_app [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [HasFactorization I J'] (j : WithTop J) :
    (recursiveWithTopI φ (I := I) (J' := J')).app j =
      ((recursiveSection φ (I := I) (J' := J')).val (op ⊤)).i.app (withTopIicTopIso.symm j) := rfl

@[simp] lemma recursiveWithTopP_app [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [HasFactorization I J'] (j : WithTop J) :
    (recursiveWithTopP φ (I := I) (J' := J')).app j =
      ((recursiveSection φ (I := I) (J' := J')).val (op ⊤)).p.app (withTopIicTopIso.symm j) := rfl

/-- The two maps on `WithTop J` factor the extended natural transformation. -/
lemma recursiveWithTop_fac [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [HasFactorization I J'] :
    recursiveWithTopI φ (I := I) (J' := J') ≫ recursiveWithTopP φ (I := I) (J' := J') =
      withTopMap φ := by
  apply NatTrans.ext
  funext j
  exact FactorizationOn.fac_app ((recursiveSection φ (I := I) (J' := J')).val (op ⊤))
    (withTopIicTopIso.symm j)

/-- The recursive intermediate diagram on the original index type. -/
@[implicit_reducible]
def recursiveZ [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : J ⥤ C :=
  withTopInitialSeg.monotone.functor ⋙ recursiveWithTopZ φ (I := I) (J' := J')

/-- The first map of the recursive factorization on the original index type. -/
@[implicit_reducible]
def recursiveI [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : X ⟶ recursiveZ φ (I := I) (J' := J') :=
  { app j := (recursiveWithTopI φ (I := I) (J' := J')).app (j : WithTop J)
    naturality {i j} f := by
      -- The original component is the extended component at `WithTop.coe j`.
      change X.map f ≫ (recursiveWithTopI φ (I := I) (J' := J')).app (j : WithTop J) =
        (recursiveWithTopI φ (I := I) (J' := J')).app (i : WithTop J) ≫
          (withTopInitialSeg.monotone.functor ⋙ recursiveWithTopZ φ).map f
      exact (recursiveWithTopI φ (I := I) (J' := J')).naturality
        (withTopInitialSeg.monotone.functor.map f) }

/-- The second map of the recursive factorization on the original index type. -/
@[implicit_reducible]
def recursiveP [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : recursiveZ φ (I := I) (J' := J') ⟶ Y :=
  { app j := (recursiveWithTopP φ (I := I) (J' := J')).app (j : WithTop J)
    naturality {i j} f := by
      -- The original component is the extended component at `WithTop.coe j`.
      change (withTopInitialSeg.monotone.functor ⋙ recursiveWithTopZ φ).map f ≫
          (recursiveWithTopP φ (I := I) (J' := J')).app (j : WithTop J) =
        (recursiveWithTopP φ (I := I) (J' := J')).app (i : WithTop J) ≫ Y.map f
      exact (recursiveWithTopP φ (I := I) (J' := J')).naturality
        (withTopInitialSeg.monotone.functor.map f) }

@[simp] lemma recursiveI_app [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [HasFactorization I J'] (j : J) :
    (recursiveI φ (I := I) (J' := J')).app j =
      (recursiveWithTopI φ (I := I) (J' := J')).app (j : WithTop J) := rfl

@[simp] lemma recursiveP_app [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [HasFactorization I J'] (j : J) :
    (recursiveP φ (I := I) (J' := J')).app j =
      (recursiveWithTopP φ (I := I) (J' := J')).app (j : WithTop J) := rfl

/-- The two recursive maps form a factorization of the original natural transformation. -/
lemma recursive_fac [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : recursiveI φ (I := I) (J' := J') ≫
      recursiveP φ (I := I) (J' := J') = φ := by
  apply NatTrans.ext
  funext j
  exact congr_app (recursiveWithTop_fac φ (I := I) (J' := J')) (j : WithTop J)


namespace FactorizationOn

variable {X Y : J ⥤ C} {φ : X ⟶ Y} {I J' : MorphismProperty C}
  [HasColimitsOfSize.{w, w} C] [HasPushouts C]

/-- The previous strict diagram presents the latching object of a presented stage. -/
def extendLatchingObjIso (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :
    latchingObj ((d.extend hf).Z) ⟨j, le_rfl⟩ ≅
      colimit d.Z := by
  let e := initialSegIioIso (Set.initialSegIic j) ⟨j, le_rfl⟩
  apply HasColimit.isoOfEquivalence e.equivalence
  exact NatIso.ofComponents
    (fun a ↦ (restrictionLTOfCoconeIso (newCocone d hf)).symm.app (e a))
    (fun f ↦ (restrictionLTOfCoconeIso (newCocone d hf)).inv.naturality
      (e.equivalence.functor.map f))

/-- The previous corner pushout presents the pushout below a presented stage. -/
lemma extendIsPushout (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :
    IsPushout (latchingMap ((Set.initialSegIic j).monotone.functor ⋙ X) ⟨j, le_rfl⟩)
      (colimMap (restrictionMap ((d.extend hf).i) ⟨j, le_rfl⟩))
      (pushout.inl (latchingMap X j) (colimMap d.i))
      ((extendLatchingObjIso d hf).hom ≫ pushout.inr (latchingMap X j) (colimMap d.i)) := by
  let eX := latchingObjInitialSegIso (Set.initialSegIic j) X ⟨j, le_rfl⟩
  let eZ := extendLatchingObjIso d hf
  exact (IsPushout.of_hasPushout _ _).of_iso' eX (Iso.refl _) eZ (Iso.refl _)
    (by
      simp only [Iso.refl_hom, Category.comp_id]
      -- Match the source latching map to the initial-segment comparison.
      change (latchingObjInitialSegIso (Set.initialSegIic j) X ⟨j, le_rfl⟩).hom ≫
          latchingMap X ((Set.initialSegIic j) ⟨j, le_rfl⟩) =
        latchingMap ((Set.initialSegIic j).monotone.functor ⋙ X) ⟨j, le_rfl⟩
      apply latchingObjInitialSegIso_hom_latchingMap)
    (by
      apply colimit.hom_ext
      intro a
      simp only [ι_colimMap_assoc]
      change _ = (extendI d hf).app
        ⟨a.val.val, a.property.le⟩ ≫ _
      rw [extendI_app_of_lt d hf a.val.val a.property]
      simp only [Functor.comp_obj, Monotone.functor_obj, Set.initialSegIic_toFun,
        Std.le_refl, Set.coe_inclusion, Set.principalSegIio_apply, latchingObjInitialSegIso,
        HasColimit.ι_isoOfEquivalence_hom_assoc, restrictionInitialSegIso_inv_app, ι_colimMap,
        extendLatchingObjIso, NatIso.ofComponents, RelIso.coe_fn_mk, Equiv.coe_fn_mk,
        Iso.app_hom, Iso.symm_hom, restrictionLTOfCoconeIso_inv_app, restrictionLT_obj,
        Iso.app_inv, Iso.symm_inv, restrictionLTOfCoconeIso_hom_app,
        HasColimit.ι_isoOfEquivalence_hom, eX, eZ]
      apply eq_of_heq
      refine (eqToHom_comp_heq _ (restriction_initialSegIioIso_obj
        (Set.initialSegIic j) X ⟨j, le_rfl⟩ a).symm).trans ?_
      apply heq_of_eq
      symm
      calc
        _ = d.i.app ⟨a.val.val, a.property⟩ ≫
            ((ofCoconeObjIso (newCocone d hf)
                a.val.val a.property).inv ≫
              (ofCoconeObjIso (newCocone d hf)
                a.val.val a.property).hom ≫
              colimit.ι d.Z ((initialSegIioIso (Set.initialSegIic j)
                ⟨j, le_rfl⟩).equivalence.functor.obj a)) := Category.assoc _ _ _
        _ = _ := congrArg (fun q ↦ d.i.app ⟨a.val.val, a.property⟩ ≫ q)
          (Iso.inv_hom_id_assoc (ofCoconeObjIso
            (newCocone d hf) a.val.val a.property) _))
    (by simp) (by dsimp [eZ]; simp)

/-- The first extension component is the chosen corner factorization. -/
lemma extend_inl_corner (d : FactorizationOn φ (Set.Iio j))
    (hf : MapFactorizationData I J' (corner d)) :
    pushout.inl (latchingMap X j) (colimMap d.i) ≫
      (hf.i ≫ (ofCoconeObjIsoPt
        (newCocone d hf)).inv) =
      (extendI d hf).app ⟨j, by simp⟩ := by
  rw [extendI_app_top]
  simp only [Category.assoc]

/-- The previous corner pushout presents the relative latching map of any equal stage. -/
@[implicit_reducible]
def extendLatchingDataOfEq (d₀ : FactorizationOn φ (Set.Iic j))
    (d : FactorizationOn φ (Set.Iio j)) (hf : MapFactorizationData I J' (corner d))
    (h : d₀ = d.extend hf) : LatchingData d₀.i ⟨j, le_rfl⟩ := by
  subst d₀
  let eZ := extendLatchingObjIso d hf
  exact
    { P := pushout (latchingMap X j) (colimMap d.i)
      inl := pushout.inl _ _
      inr := eZ.hom ≫ pushout.inr _ _
      isPushout := extendIsPushout d hf
      corner := hf.i ≫ (ofCoconeObjIsoPt
        (newCocone d hf)).inv
      inl_corner := extend_inl_corner d hf
      inr_corner := by
        apply colimit.hom_ext
        intro a
        rw [colimit_ι_latchingMap]
        -- The appended intermediate diagram uses `ofCocone` at the top.
        change _ = (ofCocone (newCocone d hf)).map
          (homOfLE a.property.le)
        rw [ofCocone_map_to_top _ a.val.val a.property]
        simp only [newCocone, Functor.const_obj_obj, Functor.comp_obj, Monotone.functor_obj,
          Set.principalSegIio_apply, extendLatchingObjIso, Set.initialSegIic_toFun,
          NatIso.ofComponents, RelIso.coe_fn_mk, Equiv.coe_fn_mk, Iso.app_hom, Iso.symm_hom,
          restrictionLTOfCoconeIso_inv_app, restrictionLT_obj, Iso.app_inv, Iso.symm_inv,
          restrictionLTOfCoconeIso_hom_app, Category.assoc,
          HasColimit.ι_isoOfEquivalence_hom_assoc, eZ]
        rfl }

/-- The corner of a presented stage belongs to the first factorization class. -/
lemma extend_corner_mem [I.RespectsIso]
    (d : FactorizationOn φ (Set.Iio j)) (hf : MapFactorizationData I J' (corner d)) :
    I (hf.i ≫ (ofCoconeObjIsoPt
      (newCocone d hf)).inv) :=
  (I.cancel_right_of_respectsIso _ _).2 hf.hi

/-- The corner of an equal presented stage belongs to the first factorization class. -/
lemma extendLatchingDataOfEq_mem [I.RespectsIso] (d₀ : FactorizationOn φ (Set.Iic j))
    (d : FactorizationOn φ (Set.Iio j)) (hf : MapFactorizationData I J' (corner d))
    (h : d₀ = d.extend hf) : I (extendLatchingDataOfEq d₀ d hf h).corner := by
  cases h
  unfold extendLatchingDataOfEq
  dsimp only
  exact extend_corner_mem d hf


end FactorizationOn


lemma recursiveWithTopI_relative [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [HasFactorization I J'] [I.RespectsIso] :
    Relative I (recursiveWithTopI φ (I := I) (J' := J')) := by
  let _ := WellFoundedLT.toOrderBot (WithTop J)
  let _ := SuccOrder.ofLinearWellFoundedLT (WithTop J)
  intro j
  let x := recursiveSection φ (I := I) (J' := J')
  let d := x.val (op ⊤)
  let s := stagePresentation (φ := withTopMap φ) (I := I) (J' := J') j
  have hs : d.restrictIic (le_top : j ≤ ⊤) = x.val (op j) :=
    x.property (homOfLE (le_top : j ≤ ⊤)).op
  have hmap : Functor.whiskerLeft (Set.initialSegIic j).monotone.functor
      (recursiveWithTopI φ (I := I) (J' := J')) = (d.restrictIic le_top).i := rfl
  let δ := extendLatchingDataOfEq (d.restrictIic le_top) s.previous s.factorization
    (hs.trans s.eq)
  cases hmap
  exact ⟨δ.unreindexInitialSeg (Set.initialSegIic j)
    (φ := recursiveWithTopI φ (I := I) (J' := J')) ⟨j, by simp⟩,
    LatchingData.unreindexInitialSeg_mem I (Set.initialSegIic j) ⟨j, by simp⟩ _
      (extendLatchingDataOfEq_mem _ _ _ _)⟩


lemma recursiveI_relative [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [HasFactorization I J'] [I.RespectsIso] :
    Relative I (recursiveI φ (I := I) (J' := J')) := by
  exact relative_whisker_initialSeg I withTopInitialSeg
    (recursiveWithTopI_relative φ (I := I) (J' := J'))

lemma recursiveP_mem [WellFoundedLT J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] [J'.RespectsIso] (j : J) :
    J' ((recursiveP φ (I := I) (J' := J')).app j) := by
  let _ := WellFoundedLT.toOrderBot (WithTop J)
  let _ := SuccOrder.ofLinearWellFoundedLT (WithTop J)
  let x := recursiveSection φ (I := I) (J' := J')
  let d := x.val (op ⊤)
  let s := stagePresentation (φ := withTopMap φ) (I := I) (J' := J') (j : WithTop J)
  have hs : d.restrictIic (le_top : (j : WithTop J) ≤ ⊤) = x.val (op (j : WithTop J)) :=
    x.property (homOfLE (le_top : (j : WithTop J) ≤ ⊤)).op
  -- Restricting the global second component gives the second component of this stage.
  change J' ((d.restrictIic (le_top : (j : WithTop J) ≤ ⊤)).p.app
    ⟨(j : WithTop J), by simp⟩)
  rw [hs]
  exact s.second_mem

/-- The named factorization produced by transfinite recursion on a well order. -/
def recursiveFactorizationData [WellFoundedLT J] [HasColimitsOfSize.{w, w} C]
    [HasPushouts C] [HasFactorization I J'] [I.RespectsIso] [J'.RespectsIso] :
    MapFactorizationData (Relative I (J := J)) (J'.functorCategory J) φ where
  Z := recursiveZ φ (I := I) (J' := J')
  i := recursiveI φ (I := I) (J' := J')
  p := recursiveP φ (I := I) (J' := J')
  fac := recursive_fac φ (I := I) (J' := J')
  hi := recursiveI_relative φ (I := I) (J' := J')
  hp j := recursiveP_mem φ (I := I) (J' := J') j

end

end HomotopicalAlgebra.Projective.WellOrder
