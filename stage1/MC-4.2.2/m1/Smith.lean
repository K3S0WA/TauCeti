/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ModelCategory.Recognition
public import TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition
public import TauCeti.CategoryTheory.Presentable.SmallObjectArgument
public import TauCeti.CategoryTheory.MorphismProperty.Generated
public import TauCeti.CategoryTheory.SmallObject.WeakFactorizationSystem

import all TauCeti.AlgebraicTopology.ModelCategory.SolutionSetCondition

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

/-- Beke's per-square density condition for a class `J` between `I` and `W`. -/
def IsDense (W I J : MorphismProperty C) : Prop :=
  ∀ ⦃A B X Y : C⦄ (i : A ⟶ B), I i → ∀ (p : X ⟶ Y), W p →
    ∀ sq : Arrow.mk i ⟶ Arrow.mk p,
      ∃ j : J.toSet, ∃ a : Arrow.mk i ⟶ j.val, ∃ b : j.val ⟶ Arrow.mk p, a ≫ b = sq

namespace Smith

variable (W I : MorphismProperty C) [I.IsSmall.{w}] [IsLocallyPresentable.{w} C]
variable (hW : SolutionSetConditionAt.{w} W I)

local instance : HasSmallObjectArgument.{w} I :=
  hasSmallObjectArgument_of_isLocallyPresentable I

/-- A chosen solution set for every member of `I`. -/
noncomputable def solutionSet (i : I.toSet) : MorphismProperty C :=
  (hW i.val.hom i.property).choose

lemma solutionSet_isSmall (i : I.toSet) : (solutionSet W I hW i).IsSmall.{w} :=
  (hW i.val.hom i.property).choose_spec.1

lemma solutionSet_le (i : I.toSet) : solutionSet W I hW i ≤ W :=
  (hW i.val.hom i.property).choose_spec.2.1

lemma solutionSet_fac (i : I.toSet) ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f)
    (sq : Arrow.mk i.val.hom ⟶ Arrow.mk f) :
    ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : solutionSet W I hW i f')
      (a : Arrow.mk i.val.hom ⟶ Arrow.mk f')
      (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq :=
  (hW i.val.hom i.property).choose_spec.2.2 f hf sq

/-- The small type indexing the maps constructed in Beke's Lemma 1.9. -/
abbrev Index := Σ i : I.toSet, Σ w : (solutionSet W I hW i).toSet, i.val ⟶ w.val

attribute [local instance] solutionSet_isSmall

example : Small.{w} (Index W I hW) := by infer_instance

variable [W.HasTwoOutOfThreeProperty] (hI : I.rlp ≤ W)

/-- The pushout corner map in Beke's construction. -/
noncomputable def corner (s : Index W I hW) :
    pushout s.2.2.left s.1.val.hom ⟶ s.2.1.val.right :=
  pushout.desc s.2.1.val.hom s.2.2.right s.2.2.w

/-- The map constructed by pushout followed by an `I`-small-object factorization. -/
noncomputable def cell (s : Index W I hW) : s.2.1.val.left ⟶
    (factorizationData I.rlp.llp I.rlp (corner W I hW s)).Z :=
  pushout.inl s.2.2.left s.1.val.hom ≫
    (factorizationData I.rlp.llp I.rlp (corner W I hW s)).i

/-- The projection from the constructed map to its solution-set map. -/
noncomputable def cellProjection (s : Index W I hW) :
    Arrow.mk (cell W I hW s) ⟶ s.2.1.val :=
  Arrow.homMk (𝟙 _) (factorizationData I.rlp.llp I.rlp (corner W I hW s)).p (by
    dsimp [cell, corner]
    rw [Category.id_comp, Category.assoc, (factorizationData ..).fac]
    simp)

/-- The square from the indexing member of `I` to the constructed map. -/
noncomputable def fromI (s : Index W I hW) : s.1.val ⟶ Arrow.mk (cell W I hW s) :=
  Arrow.homMk s.2.2.left
    (pushout.inr s.2.2.left s.1.val.hom ≫
      (factorizationData I.rlp.llp I.rlp (corner W I hW s)).i) (by
    dsimp [cell]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact pushout.condition)

lemma fromI_comp_cellProjection (s : Index W I hW) :
    fromI W I hW s ≫ cellProjection W I hW s = s.2.2 := by
  ext
  · dsimp [fromI, cellProjection]
    simp
  · dsimp [fromI, cellProjection]
    simp only [Arrow.comp_right, Category.assoc, (factorizationData ..).fac]
    simp [corner]

/-- The small class of maps produced by Beke's Lemma 1.9. -/
noncomputable def generators : MorphismProperty C := ofHoms (cell W I hW)

instance : (generators W I hW).IsSmall.{w} := by
  dsimp [generators]
  infer_instance

lemma cell_mem_generators (s : Index W I hW) : generators W I hW (cell W I hW s) :=
  ⟨s⟩

lemma cell_mem_llp (s : Index W I hW) : I.rlp.llp (cell W I hW s) := by
  apply I.rlp.llp.comp_mem
  · exact IsStableUnderCobaseChange.of_isPushout
      (IsPushout.of_hasPushout s.2.2.left s.1.val.hom) (I.le_llp_rlp _ s.1.property)
  · exact (factorizationData ..).hi

lemma cellProjection_fac (s : Index W I hW) :
    cell W I hW s ≫ (factorizationData I.rlp.llp I.rlp (corner W I hW s)).p =
      s.2.1.val.hom := by
  dsimp [cell, corner]
  rw [Category.assoc, (factorizationData ..).fac]
  simp

include hI in
lemma cell_mem_W (s : Index W I hW) : W (cell W I hW s) := by
  apply W.of_postcomp _ _ (hI _ (factorizationData ..).hp)
  rw [cellProjection_fac]
  exact solutionSet_le W I hW s.1 _ s.2.1.property

include hI in
lemma generators_le : generators W I hW ≤ I.rlp.llp ⊓ W := by
  rw [generators, ofHoms_le_iff]
  exact fun s ↦ ⟨cell_mem_llp W I hW s, cell_mem_W W I hW hI s⟩

/-- The maps of Beke's Lemma 1.9 are small and per-square dense between `I` and `W`. -/
lemma isDense_generators : IsDense W I (generators W I hW) := by
  intro A B X Y i hi p hp sq
  obtain ⟨X', Y', f', hf', a, b, hab⟩ :=
    solutionSet_fac W I hW ⟨Arrow.mk i, hi⟩ p hp sq
  let s : Index W I hW := ⟨⟨Arrow.mk i, hi⟩, ⟨Arrow.mk f', hf'⟩, a⟩
  exact ⟨⟨Arrow.mk (cell W I hW s), cell_mem_generators W I hW s⟩,
    fromI W I hW s, cellProjection W I hW s ≫ b, by
      rw [← Category.assoc, fromI_comp_cellProjection]
      exact hab⟩

end Smith

namespace CoproductSaturation

variable {α : Type w} [LinearOrder α] [SuccOrder α] [WellFoundedLT α] [OrderBot α]
variable {A B : α → C} (f : ∀ i, A i ⟶ B i) [HasCoproducts.{w} C]

/-- The value of a single-transition chain on the `i`th factor. -/
@[expose, implicit_reducible] def singleObj (i : α) (j : WithTop α) : C := if (i : WithTop α) < j then B i else A i

lemma singleObjTop (i : α) : singleObj (A := A) (B := B) i ⊤ = B i := by
  simp [singleObj]

lemma singleObjBot (i : α) : singleObj (A := A) (B := B) i ⊥ = A i := by
  simp [singleObj]

include f

/-- The transition map on the `i`th factor. -/
def singleMap (i : α) {j k : WithTop α} (h : j ≤ k) :
    singleObj (A := A) (B := B) i j ⟶ singleObj (A := A) (B := B) i k := by
  dsimp [singleObj]
  split_ifs with h₁ h₂
  · exact 𝟙 _
  · exact (h₂ (h₁.trans_le h)).elim
  · exact f i
  · exact 𝟙 _

lemma singleMap_of_lt {i : α} {j k : WithTop α} (h₁ : (i : WithTop α) < j)
    (h₂ : (i : WithTop α) < k) (h : j ≤ k) :
    singleMap (A := A) (f := f) i h = eqToHom (by simp [singleObj, h₁, h₂]) := by
  simp [singleMap, singleObj, h₁, h₂]

lemma singleMap_transition {i : α} {j k : WithTop α} (h₁ : ¬(i : WithTop α) < j)
    (h₂ : (i : WithTop α) < k) (h : j ≤ k) :
    singleMap (A := A) (f := f) i h =
      eqToHom (if_neg h₁) ≫ f i ≫ eqToHom (if_pos h₂).symm := by
  simp [singleMap, singleObj, h₁, h₂]

lemma singleMap_of_not_lt {i : α} {j k : WithTop α} (h₁ : ¬(i : WithTop α) < j)
    (h₂ : ¬(i : WithTop α) < k) (h : j ≤ k) :
    singleMap (A := A) (f := f) i h = eqToHom (by simp [singleObj, h₁, h₂]) := by
  simp [singleMap, singleObj, h₁, h₂]

/-- On the `i`th factor, replace `A i` by `B i` immediately after stage `i`. -/
@[expose, implicit_reducible] def single (f : ∀ i, A i ⟶ B i) (i : α) : WithTop α ⥤ C where
  obj := singleObj (B := B) i
  map φ := singleMap (f := f) i (leOfHom φ)
  map_id j := by
    by_cases h : (i : WithTop α) < j
    · rw [singleMap_of_lt (f := f) h h]
      simp
    · rw [singleMap_of_not_lt (f := f) h h]
      simp
  map_comp {j k l} φ ψ := by
    have h₁ := leOfHom φ
    have h₂ := leOfHom ψ
    by_cases hij : (i : WithTop α) < j
    · have hik := hij.trans_le h₁
      have hil := hik.trans_le h₂
      simp [singleMap, singleObj, hij, hik, hil]
    · by_cases hik : (i : WithTop α) < k
      · have hil := hik.trans_le h₂
        simp [singleMap, singleObj, hij, hik, hil]
      · by_cases hil : (i : WithTop α) < l
        · simp [singleMap, singleObj, hij, hik, hil]
        · simp [singleMap, singleObj, hij, hik, hil]

/-- The coproduct of the single-transition chains. -/
@[expose, implicit_reducible] def family (f : ∀ i, A i ⟶ B i) : WithTop α ⥤ Discrete α ⥤ C where
  obj j := Discrete.functor fun i ↦ singleObj (A := A) (B := B) i j
  map φ := Discrete.natTrans fun ⟨i⟩ ↦ (single (f := f) i).map φ
  map_id j := by ext ⟨i⟩; simp [single]
  map_comp φ ψ := by ext ⟨i⟩; simp [single]

private lemma family_map_app {j k : WithTop α} (φ : j ⟶ k) (i : α) :
    ((family (f := f)).map φ).app (Discrete.mk i) = (single (f := f) i).map φ := by
  change (single (f := f) i).map φ = (single (f := f) i).map φ
  rfl

/-- The transfinite chain of partial coproducts. -/
@[expose, implicit_reducible] noncomputable def chain (f : ∀ i, A i ⟶ B i) : WithTop α ⥤ C :=
  family (f := f) ⋙ colim

/-- A single-transition chain is continuous at a limit before its transition. -/
noncomputable def singleIsColimitOfNotLt (i : α) (m : WithTop α) (hm : Order.IsSuccLimit m)
    (h : ¬(i : WithTop α) < m) :
    IsColimit ((Set.principalSegIio m).cocone (single (f := f) i)) := by
  let j₀ : Set.Iio m := ⟨⊥, Order.IsSuccLimit.bot_lt hm⟩
  let c := (Set.principalSegIio m).cocone (single (f := f) i)
  have hi₀ : ¬(i : WithTop α) < (j₀ : WithTop α) := by simp [j₀]
  haveI : IsIso (c.ι.app j₀) := by
    change IsIso (singleMap (f := f) i (show (⊥ : WithTop α) ≤ m from bot_le))
    rw [singleMap_of_not_lt (f := f) hi₀ h]
    infer_instance
  let desc (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ single (f := f) i)) :=
    inv (c.ι.app j₀) ≫ s.ι.app j₀
  have fac : ∀ (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ single (f := f) i))
      (j : Set.Iio m), c.ι.app j ≫ desc s = s.ι.app j := by
    intro s j
    have hj : (j₀ : WithTop α) ≤ (j : WithTop α) := bot_le
    let φ : j₀ ⟶ j := homOfLE hj
    have hjm : ¬(i : WithTop α) < (j : WithTop α) :=
      fun hij ↦ h (hij.trans j.property)
    haveI : IsIso (((Set.principalSegIio m).monotone.functor ⋙
        single (f := f) i).map φ) := by
      change IsIso (singleMap (f := f) i hj)
      rw [singleMap_of_not_lt (f := f) hi₀ hjm]
      infer_instance
    haveI : IsIso (c.ι.app j) := by
      change IsIso (singleMap (f := f) i (le_of_lt j.property))
      rw [singleMap_of_not_lt (f := f) hjm h]
      infer_instance
    have hs := s.w φ
    have hc := c.w φ
    dsimp [desc]
    simp only [← hs, ← hc, IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc,
      IsIso.inv_hom_id_assoc]
  refine ⟨desc, fac, ?_⟩
  intro s z hz
  rw [← cancel_epi (c.ι.app j₀)]
  exact (hz j₀).trans (fac s j₀).symm

/-- A single-transition chain is continuous at a limit after its transition. -/
noncomputable def singleIsColimitOfLt (i : α) (m : WithTop α) (hm : Order.IsSuccLimit m)
    (h : (i : WithTop α) < m) :
    IsColimit ((Set.principalSegIio m).cocone (single (f := f) i)) := by
  let j₀ : Set.Iio m := ⟨Order.succ i, (Order.IsSuccLimit.succ_lt_iff hm).2 h⟩
  let c := (Set.principalSegIio m).cocone (single (f := f) i)
  have hi₀ : (i : WithTop α) < (j₀ : WithTop α) :=
    Order.lt_succ_of_not_isMax (by simp)
  haveI : IsIso (c.ι.app j₀) := by
    change IsIso (singleMap (f := f) i (le_of_lt j₀.property))
    rw [singleMap_of_lt (f := f) hi₀ h]
    infer_instance
  let desc (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ single (f := f) i)) :=
    inv (c.ι.app j₀) ≫ s.ι.app j₀
  have fac : ∀ (s : Cocone ((Set.principalSegIio m).monotone.functor ⋙ single (f := f) i))
      (j : Set.Iio m), c.ι.app j ≫ desc s = s.ι.app j := by
    intro s j
    rcases le_total j j₀ with hj | hj
    · let φ : j ⟶ j₀ := homOfLE hj
      have hs := s.w φ
      have hc := c.w φ
      dsimp [desc]
      rw [← hc]
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      exact hs
    · have hji : (i : WithTop α) < (j : WithTop α) := hi₀.trans_le hj
      let φ : j₀ ⟶ j := homOfLE hj
      haveI : IsIso (((Set.principalSegIio m).monotone.functor ⋙
          single (f := f) i).map φ) := by
        change IsIso (singleMap (f := f) i hj)
        rw [singleMap_of_lt (f := f) hi₀ hji]
        infer_instance
      haveI : IsIso (c.ι.app j) := by
        change IsIso (singleMap (f := f) i (le_of_lt j.property))
        rw [singleMap_of_lt (f := f) hji h]
        infer_instance
      have hs := s.w φ
      have hc := c.w φ
      dsimp [desc]
      simp only [← hs, ← hc, IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc,
        IsIso.inv_hom_id_assoc]
  refine ⟨desc, fac, ?_⟩
  intro s z hz
  rw [← cancel_epi (c.ι.app j₀)]
  exact (hz j₀).trans (fac s j₀).symm

noncomputable instance (i : α) : (single (f := f) i).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    by_cases h : (i : WithTop α) < m
    · exact singleIsColimitOfLt (f := f) i m hm h
    · exact singleIsColimitOfNotLt (f := f) i m hm h⟩

noncomputable instance : (family (f := f)).IsWellOrderContinuous where
  nonempty_isColimit m hm := ⟨by
    apply evaluationJointlyReflectsColimits
    rintro ⟨i⟩
    change IsColimit ((Set.principalSegIio m).cocone (single (f := f) i))
    exact (single (f := f) i).isColimitOfIsWellOrderContinuous m hm⟩

section

variable [HasIterationOfShape (WithTop α) C]

noncomputable instance : (chain (f := f)).IsWellOrderContinuous where
  nonempty_isColimit m hm :=
    ⟨isColimitOfPreserves colim ((family (f := f)).isColimitOfIsWellOrderContinuous m hm)⟩

/-- The partial coproduct at the bottom is the coproduct of the sources. -/
noncomputable def chainObjBotIso : (chain (f := f)).obj ⊥ ≅ ∐ A := by
  dsimp [chain, family]
  exact Limits.Sigma.mapIso (fun i ↦ eqToIso (singleObjBot (A := A) i))

/-- The partial coproduct at the top is the coproduct of the targets. -/
noncomputable def chainObjTopIso : (chain (f := f)).obj ⊤ ≅ ∐ B := by
  dsimp [chain, family]
  exact Limits.Sigma.mapIso (fun i ↦ eqToIso (singleObjTop (A := A) i))

/-- The terminal cocone, transported to the coproduct of the targets. -/
noncomputable def chainIncl : chain (f := f) ⟶ (Functor.const (WithTop α)).obj (∐ B) :=
  (coconeOfDiagramTerminal isTerminalTop (chain (f := f))).ι ≫
    (Functor.const (WithTop α)).map (chainObjTopIso (f := f)).hom

noncomputable def chainIsColimit : IsColimit (Cocone.mk (∐ B) (chainIncl (f := f))) :=
  IsColimit.ofIsoColimit (colimitOfDiagramTerminal isTerminalTop (chain (f := f)))
    (Cocone.ext (chainObjTopIso (f := f)) (fun _ ↦ rfl))

lemma chainObjBotIso_inv_comp_chainIncl_app_bot :
    (chainObjBotIso (f := f)).inv ≫ (chainIncl (f := f)).app ⊥ = Limits.Sigma.map f := by
  apply colimit.hom_ext
  rintro ⟨i⟩
  dsimp [chainIncl, chainObjBotIso, chainObjTopIso, chain]
  erw [Limits.Sigma.ι_mapIso_inv_assoc]
  erw [ι_colimMap_assoc]
  rw [family_map_app]
  change (eqToIso (singleObjBot (A := A) i)).inv ≫
    singleMap (f := f) i (show (⊥ : WithTop α) ≤ ⊤ from bot_le) ≫ _ = _
  rw [singleMap_transition (f := f) (by simp) (WithTop.coe_lt_top i)]
  simp [singleObj, eqToIso, Category.assoc]
  erw [Limits.Sigma.ι_mapIso_hom]
  rfl

lemma singleObj_before_self (a : α) : singleObj (A := A) (B := B) a (a : WithTop α) = A a := by
  simp [singleObj]

lemma singleObj_succ_self (a : α) :
    singleObj (A := A) (B := B) a (Order.succ (a : WithTop α)) = B a := by
  have ha : ¬IsMax (a : WithTop α) := not_isMax_iff.2 ⟨⊤, WithTop.coe_lt_top a⟩
  simp [singleObj, Order.lt_succ_of_not_isMax ha]

lemma singleObj_succ_of_ne (i a : α) (h : i ≠ a) :
    singleObj (A := A) (B := B) i (Order.succ (a : WithTop α)) =
      singleObj (A := A) (B := B) i (a : WithTop α) := by
  have ha : ¬IsMax (a : WithTop α) := not_isMax_iff.2 ⟨⊤, WithTop.coe_lt_top a⟩
  have hia : (i : WithTop α) ≠ (a : WithTop α) := by simpa using h
  by_cases hi : (i : WithTop α) < (a : WithTop α)
  · have hs := lt_of_lt_of_le hi (Order.le_succ (a : WithTop α))
    simp [singleObj, hi, hs]
  · have hai : (a : WithTop α) < (i : WithTop α) := lt_of_le_of_ne (le_of_not_gt hi) hia.symm
    have hle : ¬(i : WithTop α) ≤ (a : WithTop α) := not_le_of_gt hai
    have hs : ¬(i : WithTop α) < Order.succ (a : WithTop α) := by
      rw [Order.lt_succ_iff_of_not_isMax ha]
      exact hle
    simp [singleObj, hi, hs]

lemma singleMap_succ_self (a : α) :
    singleMap (A := A) (f := f) a (Order.le_succ (a : WithTop α)) =
      eqToHom (singleObj_before_self (f := f) a) ≫ f a ≫ eqToHom (singleObj_succ_self (f := f) a).symm := by
  exact singleMap_transition (f := f) (lt_irrefl _)
    (Order.lt_succ_of_not_isMax (by simp)) (Order.le_succ _)

lemma singleMap_succ_of_ne (i a : α) (h : i ≠ a) :
    singleMap (A := A) (f := f) i (Order.le_succ (a : WithTop α)) =
      eqToHom (singleObj_succ_of_ne (f := f) i a h).symm := by
  by_cases hi : (i : WithTop α) < (a : WithTop α)
  · have hs := lt_of_lt_of_le hi (Order.le_succ (a : WithTop α))
    exact singleMap_of_lt (f := f) hi hs _
  · have hai : (a : WithTop α) < (i : WithTop α) :=
      lt_of_le_of_ne (le_of_not_gt hi) (by simpa using h.symm)
    apply singleMap_of_not_lt (f := f) hi
    have ha : ¬IsMax (a : WithTop α) := not_isMax_iff.2 ⟨⊤, WithTop.coe_lt_top a⟩
    rw [Order.lt_succ_iff_of_not_isMax ha]
    exact not_le_of_gt hai

/-- Each successor of the partial coproduct chain is a pushout of its next basic map. -/
private lemma isPushoutChainMapSucc (a : α) :
    IsPushout
      (eqToHom (singleObj_before_self (f := f) a).symm ≫
        colimit.ι ((family (f := f)).obj (a : WithTop α)) (Discrete.mk a)) (f a)
      ((chain (f := f)).map (homOfLE (Order.le_succ (a : WithTop α))))
      (eqToHom (singleObj_succ_self (f := f) a).symm ≫
        colimit.ι ((family (f := f)).obj (Order.succ (a : WithTop α))) (Discrete.mk a)) := by
  let top := eqToHom (singleObj_before_self (f := f) a).symm ≫
    colimit.ι ((family (f := f)).obj (a : WithTop α)) (Discrete.mk a)
  let next := (chain (f := f)).map (homOfLE (Order.le_succ (a : WithTop α)))
  let bottom := eqToHom (singleObj_succ_self (f := f) a).symm ≫
    colimit.ι ((family (f := f)).obj (Order.succ (a : WithTop α))) (Discrete.mk a)
  let desc (s : PushoutCocone top (f a)) : (chain (f := f)).obj (Order.succ (a : WithTop α)) ⟶ s.pt :=
    colimit.desc _ (Cofan.mk s.pt fun i ↦ if h : i = a then by
      subst i
      exact eqToHom (singleObj_succ_self (f := f) a) ≫ s.inr
    else
      eqToHom (singleObj_succ_of_ne (f := f) i a h) ≫
        colimit.ι ((family (f := f)).obj (a : WithTop α)) (Discrete.mk i) ≫ s.inl)
  have fac : ∀ s : PushoutCocone top (f a), next ≫ desc s = s.inl ∧ bottom ≫ desc s = s.inr := by
    intro s
    constructor
    · apply colimit.hom_ext
      rintro ⟨i⟩
      dsimp [next, chain]
      erw [ι_colimMap_assoc]
      erw [colimit.ι_desc]
      rw [family_map_app]
      by_cases h : i = a
      · subst i
        change singleMap (f := f) a (Order.le_succ (a : WithTop α)) ≫ _ = _
        rw [singleMap_succ_self (f := f)]
        dsimp [desc]
        simp only [dif_pos]
        simp only [Cofan.mk_ι_app, Category.assoc]
        erw [eqToHom_trans_assoc]
        simp
        have hs := congrArg (fun t ↦ eqToHom (singleObj_before_self (f := f) a) ≫ t)
          s.condition
        dsimp only [top] at hs
        erw [Category.assoc, eqToHom_trans_assoc, Category.id_comp] at hs
        exact hs.symm
      · change singleMap (f := f) i (Order.le_succ (a : WithTop α)) ≫ _ = _
        rw [singleMap_succ_of_ne (f := f) i a h]
        dsimp [desc]
        simp only [dif_neg h]
        erw [eqToHom_trans_assoc]
        simp only [eqToHom_refl, Category.id_comp]
    · dsimp [bottom, desc]
      erw [Category.assoc]
      erw [colimit.ι_desc]
      trace_state
      dsimp only [Cofan.mk_ι_app]
      trace_state
      erw [eqToHom_trans_assoc]
      trace_state
  have w : top ≫ next = f a ≫ bottom := by
    dsimp [top, next, bottom, chain]
    erw [Category.assoc]
    erw [ι_colimMap]
    rw [family_map_app]
    change eqToHom (singleObj_before_self (f := f) a).symm ≫
      singleMap (f := f) a (Order.le_succ (a : WithTop α)) ≫ _ = _
    rw [singleMap_succ_self (f := f)]
    erw [Category.assoc, eqToHom_trans_assoc, Category.id_comp]
    simp
  refine { w := w, isColimit' := ⟨PushoutCocone.IsColimit.mk w (fun s ↦ desc s)
    (fun s ↦ (fac s).1) (fun s ↦ (fac s).2) ?_⟩ }
  · intro s z hz₁ hz₂
    apply colimit.hom_ext
    rintro ⟨i⟩
    by_cases h : i = a
    · subst i
      have hz := congrArg (fun t ↦ eqToHom (singleObj_succ_self (f := f) a) ≫ t)
        (hz₂.trans (fac s).2.symm)
      dsimp [bottom] at hz
      erw [Category.assoc, eqToHom_trans_assoc, Category.id_comp] at hz
      simpa using hz
    · have hz' := congrArg (fun t ↦ colimit.ι ((family (f := f)).obj (a : WithTop α))
          (Discrete.mk i) ≫ t) hz₁
      erw [ι_colimMap_assoc] at hz'
      rw [family_map_app] at hz'
      change singleMap (f := f) i (Order.le_succ (a : WithTop α)) ≫ _ = _ at hz'
      rw [singleMap_succ_of_ne (f := f) i a h] at hz'
      erw [colimit.ι_desc]
      rw [← cancel_epi (eqToHom (singleObj_succ_of_ne (f := f) i a h).symm)]
      simpa [desc, h, Category.assoc, eqToHom_trans_assoc] using hz'

end

#check PushoutCocone.IsColimit.mk

end CoproductSaturation

end CategoryTheory.MorphismProperty
