/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Union
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Bounded selected-cell diagrams and their arrow colimits

A bounded selected-cell diagram has fewer than `κ` selected cells and a `κ`-presentable bottom
object. The arrow functor sends a selected-cell diagram to the arrow from its bottom stage to its
chosen target. Filtered staged unions induce colimit cocones in the arrow category: their two
projections are the existing staged colimit cocones on bottom stages and targets.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

section Bounded

/-- The smallness condition on a selected-cell subdiagram. -/
structure Bounded (κ : Cardinal.{w}) [Fact κ.IsRegular] (d : SubcellDiagram h) : Prop where
  /-- The selected cell set has cardinality below `κ`. -/
  cells : HasCardinalLT d.cells κ
  /-- The bottom object is `κ`-presentable. -/
  bottom : IsCardinalPresentable (d.F.obj ⊥) κ

/-- Introduction and elimination for boundedness as an object property. -/
lemma bounded_iff (κ : Cardinal.{w}) [Fact κ.IsRegular] (d : SubcellDiagram h) :
    Bounded κ d ↔ HasCardinalLT d.cells κ ∧ IsCardinalPresentable (d.F.obj ⊥) κ :=
  ⟨fun hd ↦ ⟨hd.cells, hd.bottom⟩, fun hd ↦ ⟨hd.1, hd.2⟩⟩

end Bounded

/-- Identity stages compute by the identity natural transformation. -/
@[simp] lemma id_stages (d : SubcellDiagram h) : ((𝟙 d : Hom d d)).stages = 𝟙 d.F := rfl

/-- Identity targets compute by the identity morphism. -/
@[simp] lemma id_target (d : SubcellDiagram h) : ((𝟙 d : Hom d d)).target = 𝟙 d.target := rfl

/-- Composite stages compute by composition of natural transformations. -/
@[simp] lemma comp_stages {d e g : SubcellDiagram h} (m : d ⟶ e) (n : e ⟶ g) :
    (m ≫ n).stages = m.stages ≫ n.stages := rfl

/-- Composite targets compute by composition. -/
@[simp] lemma comp_target {d e g : SubcellDiagram h} (m : d ⟶ e) (n : e ⟶ g) :
    (m ≫ n).target = m.target ≫ n.target := rfl

/-- The underlying arrow of a selected-cell diagram, functorially in coherent inclusions. -/
@[expose, implicit_reducible]
def arrowFunctor : SubcellDiagram h ⥤ Arrow C where
  obj d := Arrow.mk d.arrow
  map {d e} m := Arrow.homMk' (m.stages.app ⊥) m.target (NatTrans.congr_app m.incl ⊥)
  map_id d := by ext <;> simp
  map_comp m n := by ext <;> simp

/-- Computation of the arrow functor on objects. -/
@[simp] lemma arrowFunctor_obj (d : SubcellDiagram h) :
    (arrowFunctor.obj d) = Arrow.mk d.arrow := rfl

/-- Computation of the left component on morphisms. -/
@[simp] lemma arrowFunctor_map_left {d e : SubcellDiagram h} (m : d ⟶ e) :
    (arrowFunctor.map m).left = m.stages.app ⊥ := rfl

/-- Computation of the right component on morphisms. -/
@[simp] lemma arrowFunctor_map_right {d e : SubcellDiagram h} (m : d ⟶ e) :
    (arrowFunctor.map m).right = m.target := rfl

/-- The map from the target of a subdiagram to the original target. -/
@[expose, implicit_reducible]
noncomputable def targetToOriginal (d : SubcellDiagram h) : d.target ⟶ Y :=
  d.isColimit.desc
    { pt := Y
      ι := d.toOriginal ≫ h.incl }

/-- Computation of a target comparison on a stage. -/
lemma incl_targetToOriginal (d : SubcellDiagram h) (j : J) :
    d.incl.app j ≫ targetToOriginal d = d.toOriginal.app j ≫ h.incl.app j := by
  exact d.isColimit.fac _ j

/-- The target comparison of the total subdiagram is the identity. -/
lemma targetToOriginal_total : targetToOriginal (total (h := h)) = 𝟙 Y := by
  apply h.isColimit.hom_ext
  intro j
  simpa [total] using (incl_targetToOriginal (total (h := h)) j)

/-- The canonical coherent inclusion of a subdiagram in the total subdiagram. -/
@[expose, implicit_reducible]
noncomputable def toTotal (d : SubcellDiagram h) : Hom d (total (h := h)) where
  stages := d.toOriginal
  target := targetToOriginal d
  cells := fun _ _ ↦ Set.mem_univ _
  overOriginal := by simp [total]
  incl := by
    ext j
    simpa [total] using (incl_targetToOriginal d j).symm
  cellular j _hj _hc a := by
    simpa [total, Category.assoc] using a.original

/-- Computation of the stage map to the total subdiagram. -/
@[simp] lemma toTotal_stages (d : SubcellDiagram h) :
    (toTotal d).stages = d.toOriginal := rfl

/-- Computation of the target map to the total subdiagram. -/
@[simp] lemma toTotal_target (d : SubcellDiagram h) :
    (toTotal d).target = targetToOriginal d := rfl

variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C]
variable [IsFiltered α]

/-- The arrow cocone over a filtered family, with point given by its staged union. -/
@[expose, implicit_reducible]
noncomputable def unionArrowCocone (D : α ⥤ SubcellDiagram h) : Cocone (D ⋙ arrowFunctor) where
  pt := Arrow.mk (union D).arrow
  ι :=
    { app a := Arrow.homMk'
        (colimit.ι (Staged.stage (stagedData D) ⊥) a)
        (colimit.ι (D ⋙ targets) a) (by
          simp [SubcellDiagram.arrow, union, Staged.incl, Staged.inclApp,
            stagedData, targets, forget])
      naturality a b u := by
        ext
        · simpa [Staged.stage, stagedData, forget] using
            colimit.w (Staged.stage (stagedData D) ⊥) u
        · simpa [targets] using colimit.w (D ⋙ targets) u }

/-- Computation of a left leg of the arrow cocone. -/
@[simp] lemma unionArrowCocone_ι_left (D : α ⥤ SubcellDiagram h) (a : α) :
    ((unionArrowCocone D).ι.app a).left =
      colimit.ι (Staged.stage (stagedData D) ⊥) a := rfl

/-- Computation of a right leg of the arrow cocone. -/
@[simp] lemma unionArrowCocone_ι_right (D : α ⥤ SubcellDiagram h) (a : α) :
    ((unionArrowCocone D).ι.app a).right = colimit.ι (D ⋙ targets) a := rfl

/-- A filtered staged union is the colimit of its member arrows in the arrow category. -/
noncomputable def unionArrowIsColimit (D : α ⥤ SubcellDiagram h) :
    IsColimit (unionArrowCocone D) := by
  apply Comma.fstSndJointlyReflectColimit
  · exact colimit.isColimit (Staged.stage (stagedData D) ⊥)
  · exact colimit.isColimit (D ⋙ targets)

/-- The under-category square induced by an arbitrary attachment of one family member. -/
@[expose, implicit_reducible]
noncomputable def underSquareOf (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells)
    (a : Attachment (I := I) (D.obj a₀).toOriginal (homOfLE (Order.le_succ j))) :
    Square (Under a₀ ⥤ C) := by
  let E := Under.forget a₀
  let X := E ⋙ Staged.stage (stagedData D) j
  let P := E ⋙ Staged.stage (stagedData D) (Order.succ j)
  let attach : (Functor.const (Under a₀)).obj a.A ⟶ X :=
    { app b := a.attaching ≫ (D.map b.hom).stages.app j
      naturality b c u := by
        rw [← Under.w u, D.map_comp]
        simp [X, E, Staged.stage, stagedData, forget, Category.assoc] }
  let incl : (Functor.const (Under a₀)).obj a.B ⟶ P :=
    { app b := a.inclusion ≫ (D.map b.hom).stages.app (Order.succ j)
      naturality b c u := by
        rw [← Under.w u, D.map_comp]
        simp [P, E, Staged.stage, stagedData, forget, Category.assoc] }
  let step : X ⟶ P :=
    { app b := (D.obj b.right).F.map (homOfLE (Order.le_succ j))
      naturality b c u := by simp [X, P, E, Staged.stage, stagedData, forget] }
  exact
    { f₁₂ := attach
      f₁₃ := (Functor.const (Under a₀)).map a.generator
      f₂₄ := step
      f₃₄ := incl
      fac := by
        ext b
        exact ((D.map b.hom).cellular j hj hc a).w }

omit [HasColimitsOfSize.{wα, wα} C] [IsFiltered α] in
/-- An arbitrary attachment is pointwise a pushout on the final under-category. -/
lemma underSquareOf_isPushout (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells)
    (a : Attachment (I := I) (D.obj a₀).toOriginal (homOfLE (Order.le_succ j))) :
    (underSquareOf D hj a₀ hc a).IsPushout := by
  apply IsPushout.of_forall_isPushout_app
  intro b
  exact (D.map b.hom).cellular j hj hc a

/-- An arbitrary attachment of a member becomes a pushout in the filtered staged union. -/
lemma union_isPushout_of_attachment (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (a₀ : α) (hc : j ∈ (D.obj a₀).cells)
    (a : Attachment (I := I) (D.obj a₀).toOriginal (homOfLE (Order.le_succ j))) :
    IsPushout (a.attaching ≫ colimit.ι (Staged.stage (stagedData D) j) a₀) a.generator
      ((Staged.diagramColimit (stagedData D)).map (homOfLE (Order.le_succ j)))
      (a.inclusion ≫ colimit.ι (Staged.stage (stagedData D) (Order.succ j)) a₀) := by
  let X := (Under.forget a₀) ⋙ Staged.stage (stagedData D) j
  let P := (Under.forget a₀) ⋙ Staged.stage (stagedData D) (Order.succ j)
  have sq : IsPushout (underSquareOf D hj a₀ hc a).f₁₂ (underSquareOf D hj a₀ hc a).f₁₃
      (underSquareOf D hj a₀ hc a).f₂₄ (underSquareOf D hj a₀ hc a).f₃₄ :=
    underSquareOf_isPushout D hj a₀ hc a
  let _ : IsConnected (Under a₀) := isConnected_of_isInitial _ (Under.mkIdInitial (X := a₀))
  let eA : colimit ((Functor.const (Under a₀)).obj a.A) ≅ a.A :=
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone _ _)
  let eB : colimit ((Functor.const (Under a₀)).obj a.B) ≅ a.B :=
    (colimit.isColimit _).coconePointUniqueUpToIso (isColimitConstCocone _ _)
  let eX : colimit X ≅ colimit (Staged.stage (stagedData D) j) :=
    Functor.Final.colimitIso (Under.forget a₀) _
  let eP : colimit P ≅ colimit (Staged.stage (stagedData D) (Order.succ j)) :=
    Functor.Final.colimitIso (Under.forget a₀) _
  apply (sq.map (colim : ((Under a₀) ⥤ C) ⥤ C)).of_iso eA eX eB eP
  · apply colimit.hom_ext; intro b
    simp [underSquareOf, eA, eX, Category.assoc]
    have hw : (D.map b.hom).stages.app j ≫ colimit.ι (Staged.stage (stagedData D) j) b.right =
        colimit.ι (Staged.stage (stagedData D) j) a₀ := by
      simpa [Staged.stage, stagedData, forget] using
        colimit.w (Staged.stage (stagedData D) j) b.hom
    simp only [hw]
  · apply colimit.hom_ext; intro b
    have hb : colimit.ι ((Functor.const (Under a₀)).obj a.B) b ≫ eB.hom = 𝟙 _ := by
      simp [eB]
    simp [underSquareOf, eA, hb]
  · apply colimit.hom_ext; intro b
    simp [underSquareOf, eX, eP, Staged.diagramColimit, Staged.stage, stagedData, forget]
  · apply colimit.hom_ext; intro b
    simp [underSquareOf, eB, eP, Category.assoc]
    have hw : (D.map b.hom).stages.app (Order.succ j) ≫
        colimit.ι (Staged.stage (stagedData D) (Order.succ j)) b.right =
        colimit.ι (Staged.stage (stagedData D) (Order.succ j)) a₀ := by
      simpa [Staged.stage, stagedData, forget] using
        colimit.w (Staged.stage (stagedData D) (Order.succ j)) b.hom
    simp only [hw]

/-- The canonical coherent inclusion of a family member in its filtered staged union. -/
@[expose, implicit_reducible]
noncomputable def toUnion (D : α ⥤ SubcellDiagram h) (a : α) : Hom (D.obj a) (union D) where
  stages :=
    { app j := colimit.ι (Staged.stage (stagedData D) j) a
      naturality j k φ := by simp [Staged.stage, stagedData, forget] }
  target := colimit.ι (D ⋙ targets) a
  cells := fun _ hj ↦ ⟨a, hj⟩
  overOriginal := by ext j; exact unionToOriginal_ι D j a
  incl := by
    ext j
    simp [union, Staged.incl, Staged.inclApp, stagedData, targets, forget]
  cellular j hj hc att := union_isPushout_of_attachment D hj a hc att

/-- Computation of a stage of the canonical union inclusion. -/
@[simp] lemma toUnion_stages_app (D : α ⥤ SubcellDiagram h) (a : α) (j : J) :
    (toUnion D a).stages.app j = colimit.ι (Staged.stage (stagedData D) j) a := rfl

/-- Computation of the target of the canonical union inclusion. -/
@[simp] lemma toUnion_target (D : α ⥤ SubcellDiagram h) (a : α) :
    (toUnion D a).target = colimit.ι (D ⋙ targets) a := rfl

omit [HasColimitsOfSize.{wα, wα} C] in
/-- Target comparisons are natural in coherent subcell inclusions. -/
lemma targetToOriginal_naturality {d e : SubcellDiagram h} (m : Hom d e) :
    m.target ≫ targetToOriginal e = targetToOriginal d := by
  apply d.isColimit.hom_ext
  intro j
  have hm := NatTrans.congr_app m.incl j
  have hs := NatTrans.congr_app m.overOriginal j
  simp only [NatTrans.comp_app] at hs
  have hm' : m.stages.app j ≫ e.incl.app j = d.incl.app j ≫ m.target := by simpa using hm
  calc
    d.incl.app j ≫ m.target ≫ targetToOriginal e =
        (m.stages.app j ≫ e.incl.app j) ≫ targetToOriginal e := by
      rw [← Category.assoc, ← hm']
    _ = m.stages.app j ≫ e.toOriginal.app j ≫ h.incl.app j := by
      rw [Category.assoc, incl_targetToOriginal]
    _ = d.toOriginal.app j ≫ h.incl.app j := by rw [← Category.assoc, hs]
    _ = d.incl.app j ≫ targetToOriginal d := (incl_targetToOriginal d j).symm

/-- The cocone from a filtered family of selected-cell arrows to the original arrow. -/
@[expose, implicit_reducible]
noncomputable def originalArrowCocone (D : α ⥤ SubcellDiagram h) :
    Cocone (D ⋙ arrowFunctor) where
  pt := Arrow.mk f
  ι :=
    { app a := Arrow.homMk' ((D.obj a).toOriginal.app ⊥ ≫ h.isoBot.hom)
        (targetToOriginal (D.obj a)) (by
          have hfac : h.isoBot.hom ≫ f = h.incl.app ⊥ := by
            have hfac := congrArg (fun q ↦ h.isoBot.hom ≫ q) h.fac.symm
            simpa only [Iso.hom_inv_id_assoc] using hfac
          rw [Category.assoc, hfac]
          exact (incl_targetToOriginal (D.obj a) ⊥).symm)
      naturality a b u := by
        ext
        · have hu : (D.map u).stages.app ⊥ ≫ (D.obj b).toOriginal.app ⊥ ≫ h.isoBot.hom =
              (D.obj a).toOriginal.app ⊥ ≫ h.isoBot.hom := by
            rw [← Category.assoc, ← NatTrans.comp_app, (D.map u).overOriginal]
          simpa using hu
        · simpa using targetToOriginal_naturality (D.map u) }

omit [HasColimitsOfSize.{wα, wα} C] [IsFiltered α] in
/-- Computation of the left leg of the original-arrow cocone. -/
@[simp] lemma originalArrowCocone_ι_left (D : α ⥤ SubcellDiagram h) (a : α) :
    ((originalArrowCocone D).ι.app a).left =
      (D.obj a).toOriginal.app ⊥ ≫ h.isoBot.hom := by
  simp [originalArrowCocone, arrowFunctor]

omit [HasColimitsOfSize.{wα, wα} C] [IsFiltered α] in
/-- Computation of the right leg of the original-arrow cocone. -/
@[simp] lemma originalArrowCocone_ι_right (D : α ⥤ SubcellDiagram h) (a : α) :
    ((originalArrowCocone D).ι.app a).right = targetToOriginal (D.obj a) := by
  simp [originalArrowCocone, arrowFunctor]

/-- If the staged union has the original bottom and target, its family presents the original arrow
as a filtered colimit in the arrow category. -/
noncomputable def originalArrowIsColimitOfIsIso (D : α ⥤ SubcellDiagram h)
    [IsIso ((union D).toOriginal.app ⊥)] [IsIso (targetToOriginal (union D))] :
    IsColimit (originalArrowCocone D) := by
  let e : (unionArrowCocone D).pt ≅ (originalArrowCocone D).pt := Arrow.isoMk' _ _
    (asIso ((union D).toOriginal.app ⊥ ≫ h.isoBot.hom))
    (asIso (targetToOriginal (union D))) (by
      have hfac : h.isoBot.hom ≫ f = h.incl.app ⊥ := by
        have hfac := congrArg (fun q ↦ h.isoBot.hom ≫ q) h.fac.symm
        simpa only [Iso.hom_inv_id_assoc] using hfac
      change ((union D).toOriginal.app ⊥ ≫ h.isoBot.hom) ≫ f =
        (union D).arrow ≫ targetToOriginal (union D)
      rw [Category.assoc, hfac]
      exact (incl_targetToOriginal (union D) ⊥).symm)
  refine IsColimit.ofIsoColimit (unionArrowIsColimit D) (Cocone.ext e ?_)
  intro a
  ext
  · change colimit.ι (Staged.stage (stagedData D) ⊥) a ≫
      (unionToOriginal D).app ⊥ ≫ h.isoBot.hom = (D.obj a).toOriginal.app ⊥ ≫ h.isoBot.hom
    simpa only [Category.assoc] using
      congrArg (fun q ↦ q ≫ h.isoBot.hom) (unionToOriginal_ι D ⊥ a)
  · exact targetToOriginal_naturality (toUnion D a)

/-- The cocone from the targets of a filtered family to the original target. -/
@[expose, implicit_reducible]
noncomputable def originalTargetCocone (D : α ⥤ SubcellDiagram h) : Cocone (D ⋙ targets) where
  pt := Y
  ι :=
    { app a := targetToOriginal (D.obj a)
      naturality a b u := by
        change (D.map u).target ≫ targetToOriginal (D.obj b) =
          targetToOriginal (D.obj a) ≫ 𝟙 Y
        exact (targetToOriginal_naturality (D.map u)).trans (Category.comp_id _).symm }

omit [HasColimitsOfSize.{wα, wα} C] [IsFiltered α] in
/-- Computation of a leg of the original target cocone. -/
@[simp] lemma originalTargetCocone_ι_app (D : α ⥤ SubcellDiagram h) (a : α) :
    (originalTargetCocone D).ι.app a = targetToOriginal (D.obj a) := rfl

/-- If the original bottom cocone is a colimit, the union's bottom comparison is an isomorphism. -/
lemma isIso_unionToOriginal_bot_of_isColimit (D : α ⥤ SubcellDiagram h)
    (hc : IsColimit (originalCocone D ⊥)) : IsIso ((union D).toOriginal.app ⊥) := by
  let e := colimit.isoColimitCocone (F := Staged.stage (stagedData D) ⊥)
    ⟨originalCocone D ⊥, hc⟩
  have he : (unionToOriginal D).app ⊥ = e.hom := by
    apply colimit.hom_ext
    intro a
    change colimit.ι (Staged.stage (stagedData D) ⊥) a ≫ (unionToOriginal D).app ⊥ =
      colimit.ι (Staged.stage (stagedData D) ⊥) a ≫ e.hom
    rw [unionToOriginal_ι]
    simp [e, originalCocone]
  change IsIso ((unionToOriginal D).app ⊥)
  rw [he]
  infer_instance

/-- If the original target cocone is a colimit, the union's target comparison is an isomorphism. -/
lemma isIso_targetToOriginal_of_isColimit (D : α ⥤ SubcellDiagram h)
    (hc : IsColimit (originalTargetCocone D)) : IsIso (targetToOriginal (union D)) := by
  let e := colimit.isoColimitCocone (F := D ⋙ targets) ⟨originalTargetCocone D, hc⟩
  have he : (targetToOriginal (union D) : colimit (D ⋙ targets) ⟶ Y) = e.hom := by
    apply colimit.hom_ext
    intro a
    rw [← toUnion_target, targetToOriginal_naturality]
    simp [e]
  rw [he]
  infer_instance

/-- Componentwise original colimits give a colimit presentation in the arrow category. -/
noncomputable def originalArrowIsColimitOfComponentColimits (D : α ⥤ SubcellDiagram h)
    (hbot : IsColimit (originalCocone D ⊥)) (htgt : IsColimit (originalTargetCocone D)) :
    IsColimit (originalArrowCocone D) := by
  let _ := isIso_unionToOriginal_bot_of_isColimit D hbot
  let _ := isIso_targetToOriginal_of_isColimit D htgt
  exact originalArrowIsColimitOfIsIso D

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
