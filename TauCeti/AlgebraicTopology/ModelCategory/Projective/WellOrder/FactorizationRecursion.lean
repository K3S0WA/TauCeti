/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Projective.WellOrder.Recursion

/-!
# Transfinite recursion for factorizations on a well-order

One-step factorizations recover their old objects exactly below the new stage. This gives
successor and limit recovery equations for Mathlib's `WellOrderInductionData`, hence a
compatible family of factorizations on every closed initial interval.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite

universe w v u

namespace HomotopicalAlgebra.Projective.WellOrder.FactorizationOn

open SmallObject SuccStruct

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]
  {X Y : J ⥤ C} {φ : X ⟶ Y} {j : J} {I J' : MorphismProperty C}

lemma restrictIic_extend (d : FactorizationOn φ (Set.Iio j))
    [HasColimit (restriction X j)] [HasColimit d.Z]
    [HasPushout (latchingMap X j) (colimMap d.i)]
    (hf : MapFactorizationData I J' (corner d)) {i : J} (hi : i < j) :
    (d.extend hf).restrictIic hi.le = d.restrictIicOfLT hi := by
  have hZ : ((d.extend hf).restrictIic hi.le).Z = (d.restrictIicOfLT hi).Z := by
    refine CategoryTheory.Functor.hext (fun a ↦ ofCocone_obj_eq (newCocone d hf)
      a.val (lt_of_le_of_lt a.property hi)) ?_
    intro a b f
    change (ofCocone (newCocone d hf)).map (homOfLE (leOfHom f) :
        (⟨a.val, a.property.trans hi.le⟩ : Set.Iic j) ⟶
        ⟨b.val, b.property.trans hi.le⟩) ≍
      d.Z.map (homOfLE (leOfHom f) :
        (⟨a.val, lt_of_le_of_lt (leOfHom f) (lt_of_le_of_lt b.property hi)⟩ : Set.Iio j) ⟶
        ⟨b.val, lt_of_le_of_lt b.property hi⟩)
    rw [ofCocone_map (newCocone d hf) a.val b.val (leOfHom f)
      (lt_of_le_of_lt b.property hi)]
    exact (eqToHom_comp_heq
      (d.Z.map (homOfLE (leOfHom f) :
        (⟨a.val, lt_of_le_of_lt (leOfHom f) (lt_of_le_of_lt b.property hi)⟩ :
          Set.Iio j) ⟶ ⟨b.val, lt_of_le_of_lt b.property hi⟩) ≫
        (ofCoconeObjIso (newCocone d hf) b.val
          (lt_of_le_of_lt b.property hi)).inv)
      (ofCocone_obj_eq (newCocone d hf) a.val
        (lt_of_le_of_lt a.property hi))).trans
      (comp_eqToHom_heq
        (d.Z.map (homOfLE (leOfHom f) :
          (⟨a.val, lt_of_le_of_lt (leOfHom f) (lt_of_le_of_lt b.property hi)⟩ :
            Set.Iio j) ⟶ ⟨b.val, lt_of_le_of_lt b.property hi⟩))
        (ofCocone_obj_eq (newCocone d hf) b.val
          (lt_of_le_of_lt b.property hi)).symm)
  apply FactorizationOn.ext hZ
  · refine natTrans_heq_of_heq_app rfl hZ _ _ ?_
    intro a
    change (extendI d hf).app ⟨a.val, a.property.trans hi.le⟩ ≍
      d.i.app ⟨a.val, lt_of_le_of_lt a.property hi⟩
    rw [extendI_app_of_lt d hf a.val (lt_of_le_of_lt a.property hi)]
    exact comp_eqToHom_heq (d.i.app ⟨a.val, lt_of_le_of_lt a.property hi⟩)
      (ofCocone_obj_eq (newCocone d hf) a.val (lt_of_le_of_lt a.property hi)).symm
  · refine natTrans_heq_of_heq_app hZ rfl _ _ ?_
    intro a
    change (extendP d hf).app ⟨a.val, a.property.trans hi.le⟩ ≍
      d.p.app ⟨a.val, lt_of_le_of_lt a.property hi⟩
    rw [extendP_app_of_lt d hf a.val (lt_of_le_of_lt a.property hi)]
    exact eqToHom_comp_heq (d.p.app ⟨a.val, lt_of_le_of_lt a.property hi⟩)
      (ofCocone_obj_eq (newCocone d hf) a.val (lt_of_le_of_lt a.property hi))


/-- The empty factorization below the least stage. -/
def empty [OrderBot J] : FactorizationOn φ (Set.Iio (⊥ : J)) where
  Z :=
    { obj := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      map := fun {i} ↦ (not_lt_bot i.property).elim
      map_id := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      map_comp := fun {i} ↦ (not_lt_bot i.property).elim }
  i :=
    { app := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      naturality := by
        intro ⟨i, hi⟩
        exact (not_lt_bot hi).elim }
  p :=
    { app := fun ⟨i, hi⟩ ↦ (not_lt_bot hi).elim
      naturality := by
        intro ⟨i, hi⟩
        exact (not_lt_bot hi).elim }
  fac := by
    apply NatTrans.ext
    funext ⟨i, hi⟩
    exact (not_lt_bot hi).elim

/-- Reindex a factorization on a closed interval to its successor's strict interval. -/
def reindexSucc [SuccOrder J] {j : J} (hj : ¬IsMax j)
    (d : FactorizationOn φ (Set.Iic j)) : FactorizationOn φ (Set.Iio (Order.succ j)) where
  Z := (LiftOn.iicIioSuccEquiv hj).symm.equivalence.functor ⋙ d.Z
  i := Functor.whiskerLeft (LiftOn.iicIioSuccEquiv hj).symm.equivalence.functor d.i
  p := Functor.whiskerLeft (LiftOn.iicIioSuccEquiv hj).symm.equivalence.functor d.p
  fac := by
    apply NatTrans.ext
    funext k
    change d.i.app ((LiftOn.iicIioSuccEquiv hj).symm k) ≫
      d.p.app ((LiftOn.iicIioSuccEquiv hj).symm k) = φ.app k.val
    exact fac_app d ((LiftOn.iicIioSuccEquiv hj).symm k)

/-- The previous section determined by a factorization at a successor's predecessor. -/
def closedSection [SuccOrder J] {j : J} (hj : ¬IsMax j)
    (d : FactorizationOn φ (Set.Iic j)) : ((Set.Iio (Order.succ j)).subtypeVal_monotone.functor.op ⋙
      factorizationPresheaf φ).sections where
  val := fun ⟨i, hi⟩ ↦ d.restrictIic ((Order.lt_succ_iff_of_not_isMax hj).1 hi)
  property := by
    intro i₁ i₂ f
    apply FactorizationOn.ext <;> cat_disch

/-- The base factorization at the least stage. -/
noncomputable def initial [OrderBot J] [HasColimitsOfSize.{w, w} C] [HasPushouts C]
    [HasFactorization I J'] : FactorizationOn φ (Set.Iic (⊥ : J)) :=
  empty.extend (factorizationData I J' (corner (empty (φ := φ))))

/-- Successor and limit data for constructing a factorization by transfinite recursion. -/
noncomputable def inductionData [OrderBot J] [SuccOrder J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :
    (factorizationPresheaf φ).WellOrderInductionData where
  succ j hj d := by
    let x := closedSection hj d
    let d' := glue x
    exact d'.extend (factorizationData I J' (corner d'))
  map_succ j hj d := by
    let x := closedSection hj d
    let d' := glue x
    change (d'.extend (factorizationData I J' (corner d'))).restrictIic
      (Order.le_succ j) = d
    rw [restrictIic_extend d' _ (Order.lt_succ_of_not_isMax hj), restrictIicOfLT_glue]
    apply FactorizationOn.ext <;> cat_disch
  lift j _hj x :=
    (glue x).extend (factorizationData I J' (corner (glue x)))
  map_lift j _hj x i hi := by
    change ((glue x).extend (factorizationData I J' (corner (glue x)))).restrictIic
      hi.le = x.val (op ⟨i, hi⟩)
    rw [restrictIic_extend, restrictIicOfLT_glue]

/-- The compatible family of interval factorizations chosen by transfinite recursion. -/
noncomputable def transfiniteSection [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] :
    (factorizationPresheaf φ).sections :=
  (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk
    (initial (φ := φ) (I := I) (J' := J'))

/-- A presentation of a recursive stage as one extension of its strict initial segment. -/
structure StagePresentation [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J'] (j : J) where
  /-- The factorization on the strict initial segment. -/
  previous : FactorizationOn φ (Set.Iio j)
  /-- The factorization chosen for the corner at the new stage. -/
  factorization : MapFactorizationData I J' (corner previous)
  /-- The recursive stage is the extension by this corner factorization. -/
  eq : (transfiniteSection (φ := φ) (I := I) (J' := J')).val (op j) =
    previous.extend factorization

variable [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  [HasColimitsOfSize.{w, w} C] [HasPushouts C] [HasFactorization I J']

lemma stagePresentation_min {j : J} (hj : IsMin j) :
    Nonempty (StagePresentation (φ := φ) (I := I) (J' := J') j) := by
  obtain rfl := hj.eq_bot
  exact ⟨{
    previous := empty
    factorization := factorizationData I J' (corner (empty (φ := φ)))
    eq := (inductionData (φ := φ) (I := I) (J' := J')).sectionsMk_val_op_bot
      (initial (φ := φ) (I := I) (J' := J')) }⟩

lemma stagePresentation_succ {j : J} (hj : ¬IsMax j) :
    Nonempty (StagePresentation (φ := φ) (I := I) (J' := J') (Order.succ j)) := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  let previous := glue (closedSection hj (x.val (op j)))
  exact ⟨{
    previous := previous
    factorization := factorizationData I J' (corner previous)
    eq := by
      change ((default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
        (initial (φ := φ) (I := I) (J' := J')) (Order.succ j)).val) = _
      rw [show default = (default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
        (initial (φ := φ) (I := I) (J' := J')) j).succ hj from Subsingleton.elim _ _]
      rfl }⟩

lemma stagePresentation_limit {j : J} (hj : Order.IsSuccLimit j) :
    Nonempty (StagePresentation (φ := φ) (I := I) (J' := J') j) := by
  let x := transfiniteSection (φ := φ) (I := I) (J' := J')
  let xs : ((Set.Iio j).subtypeVal_monotone.functor.op ⋙
    factorizationPresheaf φ).sections :=
    { val := fun i ↦ x.val (op i.unop.val)
      property := fun f ↦ x.property ((Set.Iio j).subtypeVal_monotone.functor.op.map f) }
  exact ⟨{
    previous := glue xs
    factorization := factorizationData I J' (corner (glue xs))
    eq := by
      change ((default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
        (initial (φ := φ) (I := I) (J' := J')) j).val) = _
      rw [show default = Functor.WellOrderInductionData.Extension.limit
        (d := inductionData (φ := φ) (I := I) (J' := J'))
        (val₀ := initial (φ := φ) (I := I) (J' := J')) j hj
        (fun i _ ↦ (default : (inductionData (φ := φ) (I := I) (J' := J')).Extension
          (initial (φ := φ) (I := I) (J' := J')) i)) from Subsingleton.elim _ _]
      rfl }⟩

/-- Every recursive stage has an explicit one-step presentation. -/
noncomputable def stagePresentation (j : J) : StagePresentation (φ := φ) (I := I) (J' := J') j := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj => exact (stagePresentation_min (φ := φ) hj).some
  | succ j hj _ => exact (stagePresentation_succ (φ := φ) hj).some
  | isSuccLimit j hj _ => exact (stagePresentation_limit (φ := φ) hj).some

/-- The top second component of a presented stage belongs to the second class. -/
lemma StagePresentation.second_mem [J'.RespectsIso]
    (s : StagePresentation (φ := φ) (I := I) (J' := J') j) :
    J' (((transfiniteSection (φ := φ) (I := I) (J' := J')).val (op j)).p.app
      ⟨j, le_rfl⟩) := by
  rw [s.eq]
  -- Expose the second map of the one-step extension before applying its top formula.
  change J' ((extendP s.previous s.factorization).app ⟨j, by simp⟩)
  rw [extendP_app_top]
  exact (J'.cancel_left_of_respectsIso _ _).2 s.factorization.hp

end HomotopicalAlgebra.Projective.WellOrder.FactorizationOn
