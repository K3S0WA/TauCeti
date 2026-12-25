/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.TransfiniteComposition
public import Mathlib.CategoryTheory.Presentable.Limits
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.Order.Shrink

/-!
# Presentability of stages of cell presentations

A `MorphismProperty.TransfiniteCompositionOfShape` whose steps lie in `pushouts I` is an explicit
cell presentation: it contains the well-ordered diagram, its colimit cocone, continuity at limit
stages, and a pushout witness for every successor step. Its `iic` construction is the cutoff at a
stage.

This file proves that if the base and both endpoints of every generator are `κ`-presentable and the
index has cardinality `< κ`, then every stage and the final target are `κ`-presentable. The proof
uses `SuccOrder.limitRecOn`: successor stages are pushouts of presentable objects and limit stages
are colimits of the preceding stages. This is the presentability component needed for Simpson's
Corollary 8.7.7; it does not assert the harder filtered small-subcomplex presentation theorem.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape

open CategoryTheory Limits

universe w v u

variable {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
variable {I : MorphismProperty C}
variable {J : Type w} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y}

/-- Every stage of a cell presentation of length `< κ` is `κ`-presentable, provided its base and
both endpoints of every generator are `κ`-presentable. -/
lemma isCardinalPresentable_obj_of_cell (h : (pushouts I).TransfiniteCompositionOfShape J f)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hJ : HasCardinalLT J κ)
    (hgen : ∀ {A B : C} (p : A ⟶ B), I p →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ)
    (hX : IsCardinalPresentable X κ) (j : J) : IsCardinalPresentable (h.F.obj j) κ := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    let _ : IsCardinalPresentable X κ := hX
    exact isCardinalPresentable_of_iso h.isoBot.symm κ
  | succ j hj ih =>
    obtain ⟨A, B, p, a, b, hp, sq⟩ := h.map_mem j hj
    have hshape : HasCardinalLT (Arrow WalkingSpan) κ :=
      hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)
    let _ : IsCardinalPresentable A κ := (hgen p hp).1
    let _ : IsCardinalPresentable B κ := (hgen p hp).2
    let _ : IsCardinalPresentable (h.F.obj j) κ := ih
    let _ (k : WalkingSpan) : IsCardinalPresentable ((span a p).obj k) κ := by
      cases k with
      | none => exact (hgen p hp).1
      | some k =>
        cases k with
        | left => exact ih
        | right => exact (hgen p hp).2
    exact isCardinalPresentable_of_isColimit _ sq.isColimit κ hshape
  | isSuccLimit j hj ih =>
    have hsub : HasCardinalLT (Set.Iio j) κ := hJ.of_injective _ Subtype.val_injective
    have hshape : HasCardinalLT (Arrow (Set.Iio j)) κ :=
      (hasCardinalLT_arrow_iff_of_isThin _ κ (Cardinal.IsRegular.aleph0_le Fact.out)).2 hsub
    let _ (i : Set.Iio j) : IsCardinalPresentable
        (((Set.principalSegIio j).monotone.functor ⋙ h.F).obj i) κ := ih i.val i.property
    exact isCardinalPresentable_of_isColimit _ (h.F.isColimitOfIsWellOrderContinuous j hj)
      κ hshape

/-- The target of a cell presentation of length `< κ` is `κ`-presentable under the same base and
generator hypotheses. -/
lemma isCardinalPresentable_target_of_cell (h : (pushouts I).TransfiniteCompositionOfShape J f)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hJ : HasCardinalLT J κ)
    (hgen : ∀ {A B : C} (p : A ⟶ B), I p →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ)
    (hX : IsCardinalPresentable X κ) : IsCardinalPresentable Y κ := by
  have hshape : HasCardinalLT (Arrow J) κ :=
    (hasCardinalLT_arrow_iff_of_isThin _ κ (Cardinal.IsRegular.aleph0_le Fact.out)).2 hJ
  let _ (j : J) : IsCardinalPresentable (h.F.obj j) κ :=
    isCardinalPresentable_obj_of_cell h κ hJ hgen hX j
  exact isCardinalPresentable_of_isColimit _ h.isColimit κ hshape

/-- Both endpoints of the cutoff at `j` are `κ`-presentable. -/
lemma isCardinalPresentable_cutoff (h : (pushouts I).TransfiniteCompositionOfShape J f)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hJ : HasCardinalLT J κ)
    (hgen : ∀ {A B : C} (p : A ⟶ B), I p →
      IsCardinalPresentable A κ ∧ IsCardinalPresentable B κ)
    (hX : IsCardinalPresentable X κ) (j : J) :
    IsCardinalPresentable (h.F.obj ⊥) κ ∧ IsCardinalPresentable (h.F.obj j) κ :=
  ⟨isCardinalPresentable_obj_of_cell h κ hJ hgen hX ⊥,
    isCardinalPresentable_obj_of_cell h κ hJ hgen hX j⟩

namespace CellPresentationType

/-- A nonidentity generator from the empty type to the singleton type. -/
def typeGeneratorArrow : PEmpty.{w + 1} ⟶ PUnit.{w + 1} :=
  ↾fun x ↦ PEmpty.elim x

/-- The singleton family containing `typeGeneratorArrow`. -/
def typeGenerator : MorphismProperty (Type w) :=
  ofHoms (fun _ : PUnit.{w + 1} ↦ typeGeneratorArrow.{w})

/-- Both endpoints of the concrete generator are finitely presentable. -/
lemma typeGenerator_presentable {A B : Type w} (p : A ⟶ B) (hp : typeGenerator.{w} p) :
    IsCardinalPresentable A Cardinal.aleph0.{w} ∧
      IsCardinalPresentable B Cardinal.aleph0.{w} := by
  rcases hp with ⟨i⟩
  constructor <;>
    exact (Types.isCardinalPresentable_iff Cardinal.aleph0.{w}).2
      (hasCardinalLT_of_finite _ _ le_rfl)

/-- The explicit one-cell presentation of `typeGeneratorArrow`. -/
noncomputable def typeGeneratorArrowCell :
    (pushouts typeGenerator.{w}).TransfiniteCompositionOfShape
    (Shrink.{w} (Fin 2)) typeGeneratorArrow.{w} :=
  (TransfiniteCompositionOfShape.ofMem (W := pushouts typeGenerator.{w}) _
    (le_pushouts _ _ (ofHoms.mk PUnit.unit))).ofOrderIso
    (orderIsoShrink.{w} (Fin 2)).symm

/-- The target of the concrete one-cell presentation is finitely presentable, as a specialization
of the general target theorem. -/
lemma typeGeneratorArrowTargetPresentable :
    IsCardinalPresentable PUnit.{w + 1} Cardinal.aleph0.{w} :=
  isCardinalPresentable_target_of_cell typeGeneratorArrowCell.{w} Cardinal.aleph0.{w}
    ((hasCardinalLT_iff_of_equiv (equivShrink.{w} (Fin 2)) Cardinal.aleph0.{w}).1
      (hasCardinalLT_of_finite (Fin 2) _ le_rfl)) typeGenerator_presentable
    ((Types.isCardinalPresentable_iff Cardinal.aleph0.{w}).2
      (hasCardinalLT_of_finite _ _ le_rfl))

end CellPresentationType

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape
