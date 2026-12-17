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
@[expose] def singleObj (i : α) (j : WithTop α) : C := if (i : WithTop α) < j then B i else A i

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
def single (i : α) : WithTop α ⥤ C where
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
def family : WithTop α ⥤ Discrete α ⥤ C where
  obj j := Discrete.functor fun i ↦ (single (f := f) i).obj j
  map φ := Discrete.natTrans fun ⟨i⟩ ↦ (single (f := f) i).map φ
  map_id j := by ext ⟨i⟩; simp
  map_comp φ ψ := by ext ⟨i⟩; simp

/-- The transfinite chain of partial coproducts. -/
noncomputable def chain : WithTop α ⥤ C := family (f := f) ⋙ colim

lemma chain_obj (j : WithTop α) :
    (chain (f := f)).obj j = ∐ fun i ↦ (single (f := f) i).obj j := (rfl)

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
    exact (single (f := f) i).isColimitOfIsWellOrderContinuous m hm⟩

section

variable [HasIterationOfShape (WithTop α) C]

noncomputable instance : (chain (f := f)).IsWellOrderContinuous where
  nonempty_isColimit m hm :=
    ⟨isColimitOfPreserves colim ((family (f := f)).isColimitOfIsWellOrderContinuous m hm)⟩

/-- The partial coproduct at the bottom is the coproduct of the sources. -/
noncomputable def chainObjBotIso : (chain (f := f)).obj ⊥ ≅ ∐ A :=
  eqToIso (by simp [chain, family, single, singleObj])

/-- The partial coproduct at the top is the coproduct of the targets. -/
noncomputable def chainObjTopIso : (chain (f := f)).obj ⊤ ≅ ∐ B :=
  eqToIso (by simp [chain, family, single, singleObj])

/-- The canonical cocone from partial coproducts to the coproduct of the targets. -/
noncomputable def chainIncl : chain (f := f) ⟶ (Functor.const (WithTop α)).obj (∐ B) where
  app j := colimit.desc _ (Cofan.mk _ fun i ↦ singleMap (f := f) i (show j ≤ ⊤ from le_top) ≫
    eqToHom (by simp [singleObj]) ≫ Sigma.ι B i)
  naturality {j k} φ := by
    apply colimit.hom_ext
    rintro ⟨i⟩
    simp only [singleObj]
    rw [ι_colimMap_assoc]
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
      colimit.ι_desc, colimit.ι_desc_assoc, NatTrans.comp_app, Discrete.natTrans_app,
      Category.assoc]
    exact congrArg (fun t ↦ t ≫ eqToHom (show singleObj (B := B) i ⊤ = B i by
        simp [singleObj]) ≫ Sigma.ι B i) ((single (f := f) i).map_comp φ (homOfLE le_top)).symm

end

#check ι_colimMap
#check ι_colimMap_assoc

end CoproductSaturation

end CategoryTheory.MorphismProperty
