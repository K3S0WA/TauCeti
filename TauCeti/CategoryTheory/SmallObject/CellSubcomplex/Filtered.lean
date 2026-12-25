/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Short
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Union
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Filtered unions as presentations in the arrow category

Every selected-cell subdiagram has a canonical inclusion into the total subdiagram. A filtered
staged union receives a canonical subcell morphism from every member. On underlying arrows, this
is a colimit cocone, since source and target colimits jointly reflect colimits in the arrow
category. Comparing it with the original presentation therefore reduces to showing that the
canonical union-to-total arrow morphism is an isomorphism.
-/

public section

namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram

open CategoryTheory Limits

universe wα wJ w v u

variable {C : Type u} [Category.{v} C] {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}

/-- The canonical map from a subdiagram target to the original target. -/
@[expose, implicit_reducible]
noncomputable def targetToOriginal (d : SubcellDiagram h) : d.target ⟶ Y :=
  d.isColimit.desc (Cocone.mk Y (d.toOriginal ≫ h.incl))

/-- Computation of the target map on a subdiagram cocone leg. -/
lemma targetToOriginal_fac (d : SubcellDiagram h) (j : J) :
    d.incl.app j ≫ targetToOriginal d = d.toOriginal.app j ≫ h.incl.app j :=
  d.isColimit.fac _ j

/-- The canonical inclusion of a selected-cell subdiagram into the total subdiagram. -/
@[expose, implicit_reducible]
noncomputable def toTotal (d : SubcellDiagram h) : Hom d (total (h := h)) where
  stages := d.toOriginal
  target := targetToOriginal d
  cells := fun _ _ ↦ Set.mem_univ _
  overOriginal := Category.comp_id _
  incl := by
    ext j
    exact (targetToOriginal_fac d j).symm
  cellular _ _ _ a := a.original

/-- The stages of the canonical inclusion compute by `toOriginal`. -/
@[simp] lemma toTotal_stages (d : SubcellDiagram h) :
    (toTotal d).stages = d.toOriginal := rfl

/-- The target of the canonical inclusion computes by `targetToOriginal`. -/
@[simp] lemma toTotal_target (d : SubcellDiagram h) :
    (toTotal d).target = targetToOriginal d := rfl

/-- The underlying-arrow functor on selected-cell subdiagrams. -/
@[expose, implicit_reducible]
def arrowFunctor : SubcellDiagram h ⥤ Arrow C where
  obj d := Arrow.mk d.arrow
  map m := Arrow.homMk' (m.stages.app ⊥) m.target (NatTrans.congr_app m.incl ⊥)
  map_id _ := by apply Arrow.hom_ext <;> simp [Hom.id_stages, Hom.id_target]
  map_comp _ _ := by apply Arrow.hom_ext <;> simp [Hom.comp_stages, Hom.comp_target]

/-- Objects of the arrow functor compute by `SubcellDiagram.arrow`. -/
@[simp] lemma arrowFunctor_obj (d : SubcellDiagram h) :
    arrowFunctor.obj d = Arrow.mk d.arrow := rfl

/-- Source components of the arrow functor compute by the bottom stage map. -/
@[simp] lemma arrowFunctor_map_left {d e : SubcellDiagram h} (m : Hom d e) :
    (arrowFunctor.map m).left = m.stages.app ⊥ := rfl

/-- Target components of the arrow functor compute by the target map. -/
@[simp] lemma arrowFunctor_map_right {d e : SubcellDiagram h} (m : Hom d e) :
    (arrowFunctor.map m).right = m.target := rfl

/-- Target maps to the original presentation are natural in a subcell morphism. -/
lemma targetToOriginal_naturality {d e : SubcellDiagram h} (m : Hom d e) :
    m.target ≫ targetToOriginal e = targetToOriginal d := by
  apply d.isColimit.hom_ext
  intro j
  calc
    d.incl.app j ≫ m.target ≫ targetToOriginal e =
        m.stages.app j ≫ e.incl.app j ≫ targetToOriginal e := by
      have hm : d.incl.app j ≫ m.target = m.stages.app j ≫ e.incl.app j := by
        simpa only [NatTrans.comp_app, Functor.const_map_app] using
          (NatTrans.congr_app m.incl j).symm
      rw [← Category.assoc, hm, Category.assoc]
    _ = m.stages.app j ≫ e.toOriginal.app j ≫ h.incl.app j := by
      rw [targetToOriginal_fac]
    _ = d.toOriginal.app j ≫ h.incl.app j := by
      rw [← Category.assoc, ← NatTrans.comp_app, m.overOriginal]
    _ = d.incl.app j ≫ targetToOriginal d := (targetToOriginal_fac d j).symm

/-- The canonical inclusions into the total subdiagram are natural. -/
lemma toTotal_naturality {d e : SubcellDiagram h} (m : d ⟶ e) :
    m ≫ toTotal e = toTotal d := by
  apply Hom.ext
  · exact m.overOriginal
  · exact targetToOriginal_naturality m

namespace Attachment

variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]
variable (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j) (a₀ : α)
  (hc : j ∈ (D.obj a₀).cells)

/-- The under-category square of an arbitrary attachment at a selected member cell. -/
@[expose, implicit_reducible]
noncomputable def underSquareOf (a : Attachment (I := I) (D.obj a₀).toOriginal
    (homOfLE (Order.le_succ j))) : Square (Under a₀ ⥤ C) := by
  let E := Under.forget a₀
  let X := E ⋙ Staged.stage (stagedData D) j
  let P := E ⋙ Staged.stage (stagedData D) (Order.succ j)
  let attach : (Functor.const (Under a₀)).obj a.A ⟶ X :=
    { app b := a.attaching ≫ (D.map b.hom).stages.app j
      naturality b c u := by
        rw [← Under.w u, D.map_comp]
        have hu : (D.map b.hom ≫ D.map u.right).stages.app j =
            (D.map b.hom).stages.app j ≫ (D.map u.right).stages.app j := by
          simp only [Hom.comp_stages, NatTrans.comp_app]
        have h := congrArg (fun q => a.attaching ≫ q) hu
        simpa [X, E, Staged.stage, stagedData, forget, Category.assoc] using h }
  let incl : (Functor.const (Under a₀)).obj a.B ⟶ P :=
    { app b := a.inclusion ≫ (D.map b.hom).stages.app (Order.succ j)
      naturality b c u := by
        rw [← Under.w u, D.map_comp]
        have hu : (D.map b.hom ≫ D.map u.right).stages.app (Order.succ j) =
            (D.map b.hom).stages.app (Order.succ j) ≫
              (D.map u.right).stages.app (Order.succ j) := by
          simp only [Hom.comp_stages, NatTrans.comp_app]
        have h := congrArg (fun q => a.inclusion ≫ q) hu
        simpa [P, E, Staged.stage, stagedData, forget, Category.assoc] using h }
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
/-- Every under-category square of an attachment is pointwise a pushout. -/
lemma underSquareOf_isPushout (a : Attachment (I := I) (D.obj a₀).toOriginal
    (homOfLE (Order.le_succ j))) : (underSquareOf D hj a₀ hc a).IsPushout := by
  apply IsPushout.of_forall_isPushout_app
  intro b
  exact (D.map b.hom).cellular j hj hc a

end Attachment

variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]
variable (D : α ⥤ SubcellDiagram h)

/-- An arbitrary attachment at a selected member cell becomes a pushout in the filtered union. -/
lemma union_isPushout_of {j : J} (hj : ¬IsMax j) (a₀ : α)
    (hc : j ∈ (D.obj a₀).cells) (a : Attachment (I := I) (D.obj a₀).toOriginal
      (homOfLE (Order.le_succ j))) :
    IsPushout (a.attaching ≫ colimit.ι (Staged.stage (stagedData D) j) a₀) a.generator
      ((Staged.diagramColimit (stagedData D)).map (homOfLE (Order.le_succ j)))
      (a.inclusion ≫ colimit.ι (Staged.stage (stagedData D) (Order.succ j)) a₀) := by
  let X := (Under.forget a₀) ⋙ Staged.stage (stagedData D) j
  let P := (Under.forget a₀) ⋙ Staged.stage (stagedData D) (Order.succ j)
  have sq : IsPushout (Attachment.underSquareOf D hj a₀ hc a).f₁₂
      (Attachment.underSquareOf D hj a₀ hc a).f₁₃
      (Attachment.underSquareOf D hj a₀ hc a).f₂₄
      (Attachment.underSquareOf D hj a₀ hc a).f₃₄ :=
    Attachment.underSquareOf_isPushout D hj a₀ hc a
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
    simp [Attachment.underSquareOf, eA, eX, Category.assoc]
    have hw : (D.map b.hom).stages.app j ≫ colimit.ι (Staged.stage (stagedData D) j) b.right =
        colimit.ι (Staged.stage (stagedData D) j) a₀ := by
      simpa [Staged.stage, stagedData, forget] using
        colimit.w (Staged.stage (stagedData D) j) b.hom
    simp only [hw]
  · apply colimit.hom_ext; intro b
    have hb : colimit.ι ((Functor.const (Under a₀)).obj a.B) b ≫ eB.hom = 𝟙 _ := by
      simp [eB]
    simp [Attachment.underSquareOf, eA, hb]
  · apply colimit.hom_ext; intro b
    simp [Attachment.underSquareOf, eX, eP, Staged.diagramColimit, Staged.stage,
      stagedData, forget]
  · apply colimit.hom_ext; intro b
    simp [Attachment.underSquareOf, eB, eP, Category.assoc]
    have hw : (D.map b.hom).stages.app (Order.succ j) ≫
        colimit.ι (Staged.stage (stagedData D) (Order.succ j)) b.right =
        colimit.ι (Staged.stage (stagedData D) (Order.succ j)) a₀ := by
      simpa [Staged.stage, stagedData, forget] using
        colimit.w (Staged.stage (stagedData D) (Order.succ j)) b.hom
    simp only [hw]

/-- The canonical subcell morphism from a family member to the filtered union. -/
@[expose, implicit_reducible]
noncomputable def unionHom (a₀ : α) : Hom (D.obj a₀) (union D) where
  stages :=
    { app j := colimit.ι (Staged.stage (stagedData D) j) a₀
      naturality j k φ := by simp [Staged.stage, stagedData, forget] }
  target := colimit.ι (D ⋙ targets) a₀
  cells := fun _ hj ↦ ⟨a₀, hj⟩
  overOriginal := by
    ext j
    exact unionToOriginal_ι D j a₀
  incl := by
    ext j
    simp [union, Staged.incl, Staged.inclApp, stagedData]
  cellular j hj hc a := union_isPushout_of D hj a₀ hc a

/-- The member-to-union stage map computes by the staged colimit inclusion. -/
@[simp] lemma unionHom_stages_app (a : α) (j : J) :
    (unionHom D a).stages.app j = colimit.ι (Staged.stage (stagedData D) j) a := rfl

/-- The member-to-union target map computes by the target colimit inclusion. -/
@[simp] lemma unionHom_target (a : α) :
    (unionHom D a).target = colimit.ι (D ⋙ targets) a := rfl

/-- The canonical cocone of a filtered family on its staged union. -/
@[expose, implicit_reducible]
noncomputable def unionCocone : Cocone D where
  pt := union D
  ι :=
    { app := unionHom D
      naturality a b u := by
        apply Hom.ext
        · ext j
          calc
            (D.map u ≫ unionHom D b).stages.app j =
                (D.map u).stages.app j ≫ colimit.ι (Staged.stage (stagedData D) j) b := by
              simp only [Hom.comp_stages, NatTrans.comp_app, unionHom_stages_app]
            _ = colimit.ι (Staged.stage (stagedData D) j) a :=
              colimit.w (Staged.stage (stagedData D) j) u
            _ = (unionHom D a ≫ ((Functor.const α).obj (union D)).map u).stages.app j := by
              simp only [Functor.const_obj_map]
              rw [Hom.comp_stages]
              simp only [NatTrans.comp_app, Hom.id_stages, NatTrans.id_app,
                unionHom_stages_app]
              exact (Category.comp_id _).symm
        · calc
            (D.map u ≫ unionHom D b).target = (D.map u).target ≫ colimit.ι (D ⋙ targets) b := by
              simp only [Hom.comp_target, unionHom_target]
            _ = colimit.ι (D ⋙ targets) a := colimit.w (D ⋙ targets) u
            _ = (unionHom D a ≫ ((Functor.const α).obj (union D)).map u).target := by
              simp only [Functor.const_obj_map]
              rw [Hom.comp_target]
              simp only [Hom.id_target, unionHom_target]
              exact (Category.comp_id _).symm }

/-- The union cocone computes memberwise by `unionHom`. -/
@[simp] lemma unionCocone_ι_app (a : α) : (unionCocone D).ι.app a = unionHom D a := rfl

/-- The underlying-arrow cocone of a filtered staged union. -/
@[expose, implicit_reducible]
noncomputable def unionArrowCocone : Cocone (D ⋙ arrowFunctor) :=
  arrowFunctor.mapCocone (unionCocone D)

/-- The underlying-arrow cocone is a colimit cocone, computed separately on source and target. -/
noncomputable def unionArrowIsColimit : IsColimit (unionArrowCocone D) := by
  apply Comma.fstSndJointlyReflectColimit
  · exact IsColimit.ofIsoColimit (colimit.isColimit (Staged.stage (stagedData D) ⊥))
      (Cocone.ext (Iso.refl _))
  · exact IsColimit.ofIsoColimit (colimit.isColimit (D ⋙ targets)) (Cocone.ext (Iso.refl _))

/-- The canonical arrow cocone from a filtered family to the total presentation. -/
@[expose, implicit_reducible]
noncomputable def originalArrowCocone : Cocone (D ⋙ arrowFunctor) where
  pt := arrowFunctor.obj (total (h := h))
  ι :=
    { app a := arrowFunctor.map (toTotal (D.obj a))
      naturality a b u := by
        simp only [Functor.const_obj_map]
        rw [Functor.comp_map]
        rw [← arrowFunctor.map_id (total (h := h)), ← arrowFunctor.map_comp,
          ← arrowFunctor.map_comp]
        apply arrowFunctor.congr_map
        simpa only [Category.comp_id] using toTotal_naturality (D.map u) }

omit [HasColimitsOfSize.{wα, wα} C] [IsFiltered α] in
/-- The original arrow cocone computes memberwise by `toTotal`. -/
@[simp] lemma originalArrowCocone_ι_app (a : α) :
    (originalArrowCocone D).ι.app a = arrowFunctor.map (toTotal (D.obj a)) := rfl

/-- If the union-to-total arrow map is an isomorphism, the original arrow cocone is the colimit
of the filtered family. -/
noncomputable def originalArrowIsColimit_of_isIso [IsIso (arrowFunctor.map (toTotal (union D)))] :
    IsColimit (originalArrowCocone D) := by
  let e : (unionArrowCocone D).pt ≅ (originalArrowCocone D).pt :=
    asIso (arrowFunctor.map (toTotal (union D)))
  apply IsColimit.ofIsoColimit (unionArrowIsColimit D) (Cocone.ext e (fun a ↦ ?_))
  change arrowFunctor.map (unionHom D a) ≫ arrowFunctor.map (toTotal (union D)) =
    arrowFunctor.map (toTotal (D.obj a))
  rw [← arrowFunctor.map_comp]
  exact arrowFunctor.congr_map (toTotal_naturality (unionHom D a))

end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
