/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Short
public import TauCeti.CategoryTheory.SmallObject.CellSubcomplex.Filtered
public import Mathlib.CategoryTheory.Limits.Connected
/-!
# Generic strict selected-cell inclusions
Strict selected-cell data uses the generator endpoints of the total presentation directly. A
strict inclusion preserves these attaching and generator-inclusion maps, making Simpson rigidity
available without equalities between dependent attachment structures.
-/
public section
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
open CategoryTheory Limits
universe wJ w v u
variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}
/-- Strict selected-cell attachment data using the total generator endpoints. -/
structure StrictDataG (G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j)))
  (d : SubcellDiagram h) where
  /-- The bottom comparison is an isomorphism. -/
  bottom : IsIso (d.toOriginal.app ⊥)
  /-- The attaching map of each selected cell. -/
  attaching : ∀ j (_hj : ¬IsMax j), j ∈ d.cells →
    ((G j _hj).A ⟶ d.F.obj j)
  /-- The generator inclusion of each selected cell. -/
  inclusion : ∀ j (_hj : ¬IsMax j), j ∈ d.cells →
    ((G j _hj).B ⟶ d.F.obj (Order.succ j))
  /-- Each selected cell is a pushout. -/
  sub : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.cells),
    IsPushout (attaching j _hj _hc) (G j _hj).generator
      (d.F.map (homOfLE (Order.le_succ j))) (inclusion j _hj _hc)
  /-- The attaching maps lie over the total presentation. -/
  overAttaching : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.cells),
    attaching j _hj _hc ≫ d.toOriginal.app j = (G j _hj).attaching
  /-- The generator inclusions lie over the total presentation. -/
  overInclusion : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.cells),
    inclusion j _hj _hc ≫ d.toOriginal.app (Order.succ j) =
      (G j _hj).inclusion
namespace StrictDataG
variable {d : SubcellDiagram h} (sd : StrictDataG G d)
/-- The original square of strict attachment data. -/
lemma original {j : J} (hj : ¬IsMax j) (hc : j ∈ d.cells) :
    IsPushout (sd.attaching j hj hc ≫ d.toOriginal.app j)
      (G j hj).generator
      (h.F.map (homOfLE (Order.le_succ j)))
      (sd.inclusion j hj hc ≫ d.toOriginal.app (Order.succ j)) := by
  rw [sd.overAttaching, sd.overInclusion]
  simpa [total ] using (G j hj).original
/-- Package strict data as an ordinary attachment. -/
@[expose]
noncomputable def attachment {j : J} (hj : ¬IsMax j) (hc : j ∈ d.cells) :
    Attachment (I := I) d.toOriginal (homOfLE (Order.le_succ j)) where
  A := (G j hj).A
  B := (G j hj).B
  generator := (G j hj).generator
  attaching := sd.attaching j hj hc
  inclusion := sd.inclusion j hj hc
  generator_mem := (G j hj).generator_mem
  sub := sd.sub j hj hc
  original := sd.original hj hc
end StrictDataG
/-- A selected-cell diagram with strict attachment data. -/
structure StrictObjectG (h : (pushouts I).TransfiniteCompositionOfShape J f)
  (G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
    (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))) where
  /-- The underlying selected-cell diagram. -/
  toSubcell : SubcellDiagram h
  /-- The strict attachment data. -/
  data : StrictDataG G toSubcell
namespace StrictObjectG
/-- The total strict selected-cell object. -/
@[expose]
noncomputable def total : StrictObjectG h G where
  toSubcell := SubcellDiagram.total
  data :=
    { bottom := IsIso.id _
      attaching j hj _ := (G j hj).attaching
      inclusion j hj _ := (G j hj).inclusion
      sub j hj _ := (G j hj).sub
      overAttaching j _ _ := by simp [SubcellDiagram.total ]
      overInclusion j _ _ := by simp [SubcellDiagram.total ] }
/-- The empty strict selected-cell object. -/
@[expose]
noncomputable def empty : StrictObjectG h G where
  toSubcell := SubcellDiagram.empty
  data :=
    { bottom := by
        change IsIso (h.F.map (homOfLE (bot_le : (⊥ : J) ≤ ⊥)))
        rw [show homOfLE (bot_le : (⊥ : J) ≤ ⊥) = 𝟙 _ from Subsingleton.elim _ _]
        infer_instance
      attaching j _ hc := hc.elim
      inclusion j _ hc := hc.elim
      sub j _ hc := hc.elim
      overAttaching j _ hc := hc.elim
      overInclusion j _ hc := hc.elim }
end StrictObjectG
/-- A strict inclusion of strict selected-cell objects. -/
structure StrictHomG (d e : StrictObjectG h G) where
  /-- The underlying weak inclusion. -/
  toHom : Hom d.toSubcell e.toSubcell
  /-- Compatibility of attaching maps. -/
  attaching : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.toSubcell.cells),
    d.data.attaching j _hj _hc ≫ toHom.stages.app j = e.data.attaching j _hj (toHom.cells _hc)
  /-- Compatibility of generator inclusions. -/
  inclusion : ∀ j (_hj : ¬IsMax j) (_hc : j ∈ d.toSubcell.cells),
    d.data.inclusion j _hj _hc ≫ toHom.stages.app (Order.succ j) =
      e.data.inclusion j _hj (toHom.cells _hc)
namespace StrictHomG
variable {d e : StrictObjectG h G}
/-- Extensionality of strict inclusions. -/
@[ext] lemma ext {m n : StrictHomG d e} (hmn : m.toHom = n.toHom) : m = n := by
  cases m
  cases n
  cases hmn
  rfl
/-- The identity strict inclusion. -/
def id (d : StrictObjectG h G) : StrictHomG d d where
  toHom := Hom.id d.toSubcell
  attaching j _ _ := by simp [Hom.id]
  inclusion j _ _ := by simp [Hom.id]
/-- Composition of strict inclusions. -/
def comp {d e g : StrictObjectG h G} (m : StrictHomG d e) (n : StrictHomG e g) :
    StrictHomG d g where
  toHom := Hom.comp m.toHom n.toHom
  attaching j hj hc := by
    change d.data.attaching j hj hc ≫ m.toHom.stages.app j ≫ n.toHom.stages.app j = _
    rw [← Category.assoc, m.attaching, n.attaching]
  inclusion j hj hc := by
    change d.data.inclusion j hj hc ≫ m.toHom.stages.app (Order.succ j) ≫
      n.toHom.stages.app (Order.succ j) = _
    rw [← Category.assoc, m.inclusion, n.inclusion]
/-- The canonical strict inclusion in the total presentation. -/
noncomputable def toTotal (d : StrictObjectG h G) :
    StrictHomG d (StrictObjectG.total (h := h) (G := G)) where
  toHom := SubcellDiagram.toTotal d.toSubcell
  attaching := d.data.overAttaching
  inclusion := d.data.overInclusion
/-- Bottom stages of strict maps are determined by the bottom comparison. -/
lemma stages_bot_eq (m n : StrictHomG d e) :
    m.toHom.stages.app ⊥ = n.toHom.stages.app ⊥ := by
  let _ := e.data.bottom
  rw [← cancel_mono (e.toSubcell.toOriginal.app ⊥)]
  exact (NatTrans.congr_app m.toHom.overOriginal ⊥).trans
    (NatTrans.congr_app n.toHom.overOriginal ⊥).symm
/-- Strict maps agree at every stage, by transfinite induction. -/
lemma stages_eq (m n : StrictHomG d e) : m.toHom.stages = n.toHom.stages := by
  ext j
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact stages_bot_eq m n
  | succ j hj ih =>
    by_cases hc : j ∈ d.toSubcell.cells
    · apply (d.data.sub j hj hc).hom_ext
      · rw [m.toHom.stages.naturality, n.toHom.stages.naturality, ih]
      · exact (m.inclusion j hj hc).trans (n.inclusion j hj hc).symm
    · let _ := d.toSubcell.isIso_of_not_mem j hj hc
      apply (cancel_epi (d.toSubcell.F.map (homOfLE (Order.le_succ j)))).1
      rw [m.toHom.stages.naturality, n.toHom.stages.naturality, ih]
  | isSuccLimit j hj ih =>
    apply (d.toSubcell.F.isColimitOfIsWellOrderContinuous j hj).hom_ext
    intro i
    have hm := m.toHom.stages.naturality (homOfLE i.property.le)
    have hn := n.toHom.stages.naturality (homOfLE i.property.le)
    calc
      _ = m.toHom.stages.app i.val ≫ e.toSubcell.F.map
        (homOfLE i.property.le) := hm
      _ = n.toHom.stages.app i.val ≫ e.toSubcell.F.map
        (homOfLE i.property.le) := by
        rw [ih i.val i.property]
      _ = _ := hn.symm
/-- Strict maps agree on targets as well as stages. -/
lemma toHom_eq (m n : StrictHomG d e) : m.toHom = n.toHom := by
  apply Hom.ext
  · exact stages_eq m n
  · apply d.toSubcell.isColimit.hom_ext
    intro j
    have hm := NatTrans.congr_app m.toHom.incl j
    have hn := NatTrans.congr_app n.toHom.incl j
    have hm' : m.toHom.stages.app j ≫ e.toSubcell.incl.app j =
        d.toSubcell.incl.app j ≫ m.toHom.target := by simpa using hm
    have hn' : n.toHom.stages.app j ≫ e.toSubcell.incl.app j =
        d.toSubcell.incl.app j ≫ n.toHom.target := by simpa using hn
    rw [← hm', ← hn', stages_eq m n]
/-- Strict maps are unique. -/
lemma eq (m n : StrictHomG d e) : m = n := StrictHomG.ext (toHom_eq m n)
end StrictHomG
/-- The category of strict selected-cell objects. -/
instance : Category (StrictObjectG h G) where
  Hom := StrictHomG
  id := StrictHomG.id
  comp := StrictHomG.comp
  id_comp _f := StrictHomG.eq _ _
  comp_id _f := StrictHomG.eq _ _
  assoc _f _g _h := StrictHomG.eq _ _
end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
open CategoryTheory Limits
universe wα wJ w v u
variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}
namespace StrictObjectG
/-- The underlying selected-cell diagram functor. -/
@[expose, implicit_reducible]
def forget : StrictObjectG h G ⥤ SubcellDiagram h where
  obj d := d.toSubcell
  map m := m.toHom
end StrictObjectG
namespace StrictObjectG
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]
/-- The original bottom cocone of strict objects is a colimit. -/
noncomputable def originalBottomIsColimit (D : α ⥤ StrictObjectG h G) :
    IsColimit (originalCocone (D ⋙ StrictObjectG.forget) ⊥) := by
  let _ : IsConnected α := IsFiltered.isConnected α
  let _ (a : α) : IsIso ((originalCocone (D ⋙ StrictObjectG.forget) ⊥).ι.app a) :=
    (D.obj a).data.bottom
  let _ : IsIso (originalCocone (D ⋙ StrictObjectG.forget) ⊥).ι :=
    NatIso.isIso_of_isIso_app _
  exact (originalCocone (D ⋙ StrictObjectG.forget) ⊥).isColimitOfIsIsoColimMapι
end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictObjectG
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
open CategoryTheory Limits
universe wα wJ w v u
variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]
/-- Full cell coverage propagates an isomorphism at a selected cell to its successor. -/
lemma isIso_unionToOriginal_succ (D : α ⥤ SubcellDiagram h) {j : J} (hj : ¬IsMax j)
    (hc : j ∈ unionCells D) [IsIso ((unionToOriginal D).app j)] :
    IsIso ((unionToOriginal D).app (Order.succ j)) := by
  obtain ⟨a, ha⟩ := hc
  let att := unionAttachment D hj a ha
  have sq := att.original.of_left ((unionToOriginal D).naturality
    (homOfLE (Order.le_succ j))).symm att.sub
  exact sq.isIso_inr_of_isIso
/-- If every cell occurs in a filtered family, an initial stage isomorphism propagates to every
stage of the staged union. -/
lemma isIso_unionToOriginal_of_coverage (D : α ⥤ SubcellDiagram h)
    (hbot : IsIso ((unionToOriginal D).app ⊥))
    (hc : ∀ j, ¬IsMax j → j ∈ unionCells D) (j : J) :
    IsIso ((unionToOriginal D).app j) := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    obtain rfl := hj.eq_bot
    exact hbot
  | succ j hj ih =>
    let _ := ih
    exact isIso_unionToOriginal_succ D hj (hc j hj)
  | isSuccLimit m hm ih =>
    let E := (Set.principalSegIio m).monotone.functor
    let _cU := (Set.principalSegIio m).cocone (union D).F
    let _cH := (Set.principalSegIio m).cocone h.F
    let hU := (union D).F.isColimitOfIsWellOrderContinuous m hm
    let hH := h.F.isColimitOfIsWellOrderContinuous m hm
    let _ (i : Set.Iio m) : IsIso ((unionToOriginal D).app i.val) := ih i.val i.property
    let τ : E ⋙ (union D).F ≅ E ⋙ h.F := NatIso.ofComponents
      (fun i => asIso ((unionToOriginal D).app i.val))
      (fun φ => (unionToOriginal D).naturality (E.map φ))
    let e := hU.coconePointsIsoOfNatIso hH τ
    have he : e.hom = (unionToOriginal D).app m := by
      apply hU.hom_ext
      intro i
      rw [hU.comp_coconePointsIsoOfNatIso_hom]
      exact ((unionToOriginal D).naturality (homOfLE i.property.le)).symm
    rw [← he]
    infer_instance
/-- Cell coverage makes every original stage a colimit of the member comparisons. -/
noncomputable def originalStageIsColimitOfCoverage (D : α ⥤ SubcellDiagram h)
    (hbot : IsIso ((unionToOriginal D).app ⊥))
    (hc : ∀ j, ¬IsMax j → j ∈ unionCells D) (j : J) :
    IsColimit (originalCocone D j) := by
  let _ : IsIso ((unionToOriginal D).app ⊥) := hbot
  let _ := isIso_unionToOriginal_of_coverage D hbot hc j
  exact IsColimit.ofIsoColimit (colimit.isColimit _)
    (Cocone.ext (asIso ((unionToOriginal D).app j)) (fun a ↦ unionToOriginal_ι D j a))
end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
open CategoryTheory Limits
universe wα wJ w v u
variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]
/-- A cell-covering filtered family with the original bottom presents the original arrow. -/
noncomputable def originalArrowIsColimitOfCoverage (D : α ⥤ SubcellDiagram h)
    (hbot : IsIso ((unionToOriginal D).app ⊥))
    (hc : ∀ j, ¬IsMax j → j ∈ unionCells D) :
    IsColimit (originalArrowCocone D) := by
  let _ : IsIso ((union D).toOriginal.app ⊥) := hbot
  let _ (j : J) := isIso_unionToOriginal_of_coverage D hbot hc j
  let τ : (union D).F ≅ h.F := NatIso.ofComponents
    (fun j => asIso ((unionToOriginal D).app j))
    (fun φ => (unionToOriginal D).naturality φ)
  let e := (union D).isColimit.coconePointsIsoOfNatIso h.isColimit τ
  have he : e.hom = targetToOriginal (union D) := by
    apply (union D).isColimit.hom_ext
    intro j
    rw [(union D).isColimit.comp_coconePointsIsoOfNatIso_hom]
    exact (incl_targetToOriginal (union D) j).symm
  let _ : IsIso (targetToOriginal (union D)) := by rw [← he]; infer_instance
  exact originalArrowIsColimitOfIsIso D
end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictObjectG
open CategoryTheory Limits
universe wα wJ w v u
variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}
variable {α : Type wα} [Category.{wα} α] [HasColimitsOfSize.{wα, wα} C] [IsFiltered α]
/-- A cell-covering filtered family of strict bounded objects presents the original arrow. -/
noncomputable def originalArrowIsColimitOfCoverage (D : α ⥤ StrictObjectG h G)
    (hc : ∀ j, ¬IsMax j → j ∈ unionCells (D ⋙ StrictObjectG.forget)) :
    IsColimit (originalArrowCocone (D ⋙ StrictObjectG.forget)) :=
  SubcellDiagram.originalArrowIsColimitOfCoverage (D ⋙ StrictObjectG.forget)
    (isIso_unionToOriginal_bot_of_isColimit _ (originalBottomIsColimit D)) hc
/-- Every original stage of a cell-covering strict family is a filtered colimit. -/
noncomputable def originalStageIsColimitOfCoverage (D : α ⥤ StrictObjectG h G)
    (hc : ∀ j, ¬IsMax j → j ∈ unionCells (D ⋙ StrictObjectG.forget)) (j : J) :
    IsColimit (originalCocone (D ⋙ StrictObjectG.forget) j) :=
  SubcellDiagram.originalStageIsColimitOfCoverage (D ⋙ StrictObjectG.forget)
    (isIso_unionToOriginal_bot_of_isColimit _ (originalBottomIsColimit D)) hc j
end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram.StrictObjectG
namespace CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
open CategoryTheory Limits
universe wκ wα wJ w v u
variable {C : Type u} [Category.{v} C]
variable {I : MorphismProperty C}
variable {J : Type wJ} [LinearOrder J] [SuccOrder J] [OrderBot J] [WellFoundedLT J]
variable {X Y : C} {f : X ⟶ Y} {h : (pushouts I).TransfiniteCompositionOfShape J f}
variable {G : ∀ (j : J) (_hj : ¬IsMax j), Attachment (I := I)
  (SubcellDiagram.total (h := h)).toOriginal (homOfLE (Order.le_succ j))}
variable {α : Type wα} [Category.{wα} α]
/-- A bounded family of attaching maps stabilizes in a cardinal-filtered presentation. -/
lemma attaching_stabilizes (κ : Cardinal.{wκ}) [Fact κ.IsRegular]
    (D : α ⥤ SubcellDiagram h) [EssentiallySmall.{wκ} α] [IsCardinalFiltered α κ]
    {j : J} (hc : IsColimit (originalCocone D j))
    {A : C} [IsCardinalPresentable A κ] {a : α} {ι : Type wκ} (hι : HasCardinalLT ι κ)
    (u : ι → (A ⟶ (D.obj a).F.obj j))
    (hu : ∀ k l, u k ≫ (D.obj a).toOriginal.app j = u l ≫ (D.obj a).toOriginal.app j) :
    ∃ (b : α) (v : a ⟶ b), ∀ k l,
      u k ≫ (D.map v).stages.app j = u l ≫ (D.map v).stages.app j := by
  simpa [originalCocone, Staged.stage, stagedData, forget] using
    (IsCardinalPresentable.exists_eq_of_isColimit'_of_hasCardinalLT κ hc hι u hu)
end CategoryTheory.MorphismProperty.TransfiniteCompositionOfShape.SubcellDiagram
